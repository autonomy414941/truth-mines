module

public import TruthMines.Results.StrongErrorReductionQPCP.CircuitTemplateStrong
public import TruthMines.Results.StrongErrorReductionQPCP.MarriottWatrousTeleport

/-!
# Polynomial-Time `FinStackTM2` Compiler and Schedule Polynomial Bounds for `StrongErrorReductionQPCP`

Establishes:
1. Polynomial-time `FinStackTM2` computability (`PolyCompP`) of integer division `a / b`,
   power-of-two ceiling `2 ^ Nat.clog 2 m`, and the full parameter schedule `(strongLogR, strongR,
   strongT, strongN, strongKThresh)`.
2. Dynamic-`R` polynomial-time `TM2` synthesis of `selectTemplateStrong` and
   `verifyTemplateStrong`, yielding `composeStrongUniformCompilerTM`
   (`Nonempty (FinStackTM2ComputableInPolyTime id encodeGateNonAdaptive ...)`).
3. Explicit `Polynomial ℕ` bounds `(polyStrongWorkspace, pL, polyStrongGates)` on workspace width,
   query-index width, and total elementary `UnivGate` count of the compiled non-adaptive verifier.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.StrongErrorReductionQPCP

open TruthMines.Core.Complexity.FiniteStackTM2

/-! ## 0. Proof-Irrelevant `PolyCompP` Combinators (Preventing Symbolic `Polynomial.comp` Blowup) -/

/-- Existence of a polynomial-time finite-stack `TM2` (`PolyComp`) between `TreeEnc` types. -/
abbrev PolyCompP {α β : Type}
    (ea : Results.PerfectCompletenessQPCP.TreeEnc α) (eb : Results.PerfectCompletenessQPCP.TreeEnc β)
    (f : α → β) : Prop :=
  Nonempty (Results.PerfectCompletenessQPCP.PolyComp ea eb f)

namespace PolyCompP

lemma ofRaw {α β : Type}
    {ea : Results.PerfectCompletenessQPCP.TreeEnc α} {eb : Results.PerfectCompletenessQPCP.TreeEnc β}
    {f : α → β} (h : Results.PerfectCompletenessQPCP.PolyComp ea eb f) : PolyCompP ea eb f := ⟨h⟩

lemma idComp {α : Type} (ea : Results.PerfectCompletenessQPCP.TreeEnc α) :
    PolyCompP ea ea _root_.id := ⟨Results.PerfectCompletenessQPCP.PolyComp.idComp ea⟩

lemma const {α β : Type} (ea : Results.PerfectCompletenessQPCP.TreeEnc α)
    (eb : Results.PerfectCompletenessQPCP.TreeEnc β) (b : β) :
    PolyCompP ea eb (fun _ => b) := ⟨Results.PerfectCompletenessQPCP.PolyComp.const ea eb b⟩

lemma fst {α β : Type} (ea : Results.PerfectCompletenessQPCP.TreeEnc α)
    (eb : Results.PerfectCompletenessQPCP.TreeEnc β) :
    PolyCompP (Results.PerfectCompletenessQPCP.pairEnc ea eb) ea Prod.fst :=
  ⟨Results.PerfectCompletenessQPCP.PolyComp.fst ea eb⟩

lemma snd {α β : Type} (ea : Results.PerfectCompletenessQPCP.TreeEnc α)
    (eb : Results.PerfectCompletenessQPCP.TreeEnc β) :
    PolyCompP (Results.PerfectCompletenessQPCP.pairEnc ea eb) eb Prod.snd :=
  ⟨Results.PerfectCompletenessQPCP.PolyComp.snd ea eb⟩

lemma seq {α β γ : Type}
    {ea : Results.PerfectCompletenessQPCP.TreeEnc α} {eb : Results.PerfectCompletenessQPCP.TreeEnc β}
    {ec : Results.PerfectCompletenessQPCP.TreeEnc γ} {f : α → β} {g : β → γ}
    (hf : PolyCompP ea eb f) (hg : PolyCompP eb ec g) :
    PolyCompP ea ec (g ∘ f) := by
  rcases hf with ⟨cf⟩; rcases hg with ⟨cg⟩; exact ⟨cf.seq cg⟩

lemma pair {α β γ : Type}
    {ea : Results.PerfectCompletenessQPCP.TreeEnc α} {eb : Results.PerfectCompletenessQPCP.TreeEnc β}
    {ec : Results.PerfectCompletenessQPCP.TreeEnc γ} {f : α → β} {g : α → γ}
    (hf : PolyCompP ea eb f) (hg : PolyCompP ea ec g) :
    PolyCompP ea (Results.PerfectCompletenessQPCP.pairEnc eb ec) (fun a => (f a, g a)) := by
  rcases hf with ⟨cf⟩; rcases hg with ⟨cg⟩; exact ⟨Results.PerfectCompletenessQPCP.PolyComp.pair cf cg⟩

lemma congr {α β : Type}
    {ea : Results.PerfectCompletenessQPCP.TreeEnc α} {eb : Results.PerfectCompletenessQPCP.TreeEnc β}
    {f g : α → β} (hfg : ∀ a, f a = g a) (hf : PolyCompP ea eb f) :
    PolyCompP ea eb g := by
  rcases hf with ⟨cf⟩; exact ⟨Results.PerfectCompletenessQPCP.PolyComp.congr hfg cf⟩

lemma ite {α β : Type}
    {ea : Results.PerfectCompletenessQPCP.TreeEnc α} {eb : Results.PerfectCompletenessQPCP.TreeEnc β}
    {c : α → Bool} {t e : α → β}
    (hc : PolyCompP ea Results.PerfectCompletenessQPCP.boolEnc c)
    (ht : PolyCompP ea eb t) (he : PolyCompP ea eb e) :
    PolyCompP ea eb (fun a => if c a then t a else e a) := by
  rcases hc with ⟨cc⟩; rcases ht with ⟨ct⟩; rcases he with ⟨ce⟩
  exact ⟨Results.PerfectCompletenessQPCP.PolyComp.ite cc ct ce⟩

lemma add {α : Type} {ea : Results.PerfectCompletenessQPCP.TreeEnc α} {f g : α → ℕ}
    (hf : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc f)
    (hg : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc g) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc (fun a => f a + g a) := by
  rcases hf with ⟨cf⟩; rcases hg with ⟨cg⟩; exact ⟨Results.PerfectCompletenessQPCP.PolyComp.add cf cg⟩

lemma sub {α : Type} {ea : Results.PerfectCompletenessQPCP.TreeEnc α} {f g : α → ℕ}
    (hf : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc f)
    (hg : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc g) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc (fun a => f a - g a) := by
  rcases hf with ⟨cf⟩; rcases hg with ⟨cg⟩; exact ⟨Results.PerfectCompletenessQPCP.PolyComp.sub cf cg⟩

lemma mul {α : Type} {ea : Results.PerfectCompletenessQPCP.TreeEnc α} {f g : α → ℕ}
    (hf : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc f)
    (hg : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc g) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc (fun a => f a * g a) := by
  rcases hf with ⟨cf⟩; rcases hg with ⟨cg⟩; exact ⟨Results.PerfectCompletenessQPCP.PolyComp.mul cf cg⟩

lemma appendRaw {α : Type} {ea : Results.PerfectCompletenessQPCP.TreeEnc α}
    {f g : α → List Results.PerfectCompletenessQPCP.CircuitSym}
    (hf : PolyCompP ea Results.PerfectCompletenessQPCP.rawEnc f)
    (hg : PolyCompP ea Results.PerfectCompletenessQPCP.rawEnc g) :
    PolyCompP ea Results.PerfectCompletenessQPCP.rawEnc (fun a => f a ++ g a) := by
  rcases hf with ⟨cf⟩; rcases hg with ⟨cg⟩
  exact ⟨Results.PerfectCompletenessQPCP.PolyComp.appendRaw cf cg⟩

lemma conjRevRaw {α : Type} {ea : Results.PerfectCompletenessQPCP.TreeEnc α}
    {f g : α → List Results.PerfectCompletenessQPCP.CircuitSym}
    (hf : PolyCompP ea Results.PerfectCompletenessQPCP.rawEnc f)
    (hg : PolyCompP ea Results.PerfectCompletenessQPCP.rawEnc g) :
    PolyCompP ea Results.PerfectCompletenessQPCP.rawEnc
      (fun a => Results.PerfectCompletenessQPCP.conjRevRawFn (f a) (g a)) := by
  rcases hf with ⟨cf⟩; rcases hg with ⟨cg⟩
  exact ⟨Results.PerfectCompletenessQPCP.PolyComp.conjRevRaw cf cg⟩

lemma flatMapRange {α : Type} {ea : Results.PerfectCompletenessQPCP.TreeEnc α}
    {cnt : α → ℕ} {body : α × ℕ → List Results.PerfectCompletenessQPCP.CircuitSym}
    (hcnt : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc cnt)
    (hbody : PolyCompP (Results.PerfectCompletenessQPCP.pairEnc ea Results.PerfectCompletenessQPCP.natEnc)
      Results.PerfectCompletenessQPCP.rawEnc body) :
    PolyCompP ea Results.PerfectCompletenessQPCP.rawEnc
      (fun a => (List.range (cnt a)).flatMap fun i => body (a, i)) := by
  rcases hcnt with ⟨cc⟩; rcases hbody with ⟨cb⟩
  exact ⟨Results.PerfectCompletenessQPCP.PolyComp.flatMapRange cc cb⟩

lemma gate1 {α : Type} {ea : Results.PerfectCompletenessQPCP.TreeEnc α}
    (op : Results.PerfectCompletenessQPCP.CircuitSym) {a : α → ℕ}
    (ha : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc a) :
    PolyCompP ea Results.PerfectCompletenessQPCP.rawEnc
      (fun x => Results.PerfectCompletenessQPCP.rawGate1 op (a x)) := by
  rcases ha with ⟨ca⟩; exact ⟨Results.PerfectCompletenessQPCP.PolyComp.gate1 op ca⟩

lemma gate2 {α : Type} {ea : Results.PerfectCompletenessQPCP.TreeEnc α}
    (op : Results.PerfectCompletenessQPCP.CircuitSym) {a b : α → ℕ}
    (ha : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc a)
    (hb : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc b) :
    PolyCompP ea Results.PerfectCompletenessQPCP.rawEnc
      (fun x => Results.PerfectCompletenessQPCP.rawGate2 op (a x) (b x)) := by
  rcases ha with ⟨ca⟩; rcases hb with ⟨cb⟩
  exact ⟨Results.PerfectCompletenessQPCP.PolyComp.gate2 op ca cb⟩

lemma gate3 {α : Type} {ea : Results.PerfectCompletenessQPCP.TreeEnc α}
    (op : Results.PerfectCompletenessQPCP.CircuitSym) {a b c : α → ℕ}
    (ha : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc a)
    (hb : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc b)
    (hc : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.rawEnc
      (fun x => Results.PerfectCompletenessQPCP.rawGate3 op (a x) (b x) (c x)) := by
  rcases ha with ⟨ca⟩; rcases hb with ⟨cb⟩; rcases hc with ⟨cc⟩
  exact ⟨Results.PerfectCompletenessQPCP.PolyComp.gate3 op ca cb cc⟩

lemma cswap {α : Type} {ea : Results.PerfectCompletenessQPCP.TreeEnc α} {ctrl a b : α → ℕ}
    (hctrl : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc ctrl)
    (ha : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc a)
    (hb : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc b) :
    PolyCompP ea Results.PerfectCompletenessQPCP.rawEnc
      (fun x => Results.PerfectCompletenessQPCP.cswapRaw (ctrl x) (a x) (b x)) := by
  rcases hctrl with ⟨cc⟩; rcases ha with ⟨ca⟩; rcases hb with ⟨cb⟩
  exact ⟨Results.PerfectCompletenessQPCP.cswapComp cc ca cb⟩

lemma prefixMatchConst {α : Type} {ea : Results.PerfectCompletenessQPCP.TreeEnc α} (patBit : Bool)
    {K accBase : α → ℕ} {inpFn : α → ℕ → ℕ}
    (hK : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc K)
    (hInp : PolyCompP (Results.PerfectCompletenessQPCP.pairEnc ea Results.PerfectCompletenessQPCP.natEnc)
      Results.PerfectCompletenessQPCP.natEnc (fun p => inpFn p.1 p.2))
    (hAccBase : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc accBase) :
    PolyCompP ea Results.PerfectCompletenessQPCP.rawEnc
      (fun x => Results.PerfectCompletenessQPCP.prefixMatchConstRaw (K x) (inpFn x) patBit (accBase x)) := by
  rcases hK with ⟨cK⟩; rcases hInp with ⟨cI⟩; rcases hAccBase with ⟨cA⟩
  exact ⟨Results.PerfectCompletenessQPCP.prefixMatchConstComp patBit cK cI cA⟩

lemma prefixMatchLinear {α : Type} {ea : Results.PerfectCompletenessQPCP.TreeEnc α} (patBit : Bool)
    {K base accBase : α → ℕ}
    (hK : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc K)
    (hBase : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc base)
    (hAccBase : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc accBase) :
    PolyCompP ea Results.PerfectCompletenessQPCP.rawEnc
      (fun x => Results.PerfectCompletenessQPCP.prefixMatchConstRaw (K x) (fun i => base x + i)
        patBit (accBase x)) := by
  rcases hK with ⟨cK⟩; rcases hBase with ⟨cB⟩; rcases hAccBase with ⟨cA⟩
  let cInp := Results.PerfectCompletenessQPCP.PolyComp.add
    ((Results.PerfectCompletenessQPCP.PolyComp.fst ea Results.PerfectCompletenessQPCP.natEnc).seq cB)
    (Results.PerfectCompletenessQPCP.PolyComp.snd ea Results.PerfectCompletenessQPCP.natEnc)
  exact ⟨Results.PerfectCompletenessQPCP.prefixMatchConstComp patBit
    (inpFn := fun x i => base x + i) cK cInp cA⟩

lemma eqBitBlock {α : Type} {ea : Results.PerfectCompletenessQPCP.TreeEnc α}
    {K aBase bBase scrBase outW : α → ℕ}
    (hK : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc K)
    (hA : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc aBase)
    (hB : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc bBase)
    (hScr : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc scrBase)
    (hOut : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc outW) :
    PolyCompP ea Results.PerfectCompletenessQPCP.rawEnc
      (fun x => Results.PerfectCompletenessQPCP.eqBitBlockRaw (K x) (aBase x) (bBase x) (scrBase x) (outW x)) := by
  rcases hK with ⟨cK⟩; rcases hA with ⟨cA⟩; rcases hB with ⟨cB⟩
  rcases hScr with ⟨cS⟩; rcases hOut with ⟨cO⟩
  exact ⟨Results.PerfectCompletenessQPCP.eqBitBlockComp cK cA cB cS cO⟩

lemma oneHotCount {α : Type} {ea : Results.PerfectCompletenessQPCP.TreeEnc α}
    {C indBase dpBase : α → ℕ}
    (hC : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc C)
    (hInd : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc indBase)
    (hDp : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc dpBase) :
    PolyCompP ea Results.PerfectCompletenessQPCP.rawEnc
      (fun x => Results.PerfectCompletenessQPCP.oneHotCountRaw (C x) (indBase x) (dpBase x)) := by
  rcases hC with ⟨cC⟩; rcases hInd with ⟨cI⟩; rcases hDp with ⟨cD⟩
  exact ⟨Results.PerfectCompletenessQPCP.oneHotCountComp cC cI cD⟩

lemma dummyTrial {α : Type} {ea : Results.PerfectCompletenessQPCP.TreeEnc α} (q : ℕ)
    {w L oneW scrW blkBase : α → ℕ} {stages : α → List Results.PerfectCompletenessQPCP.CircuitSym}
    (hw : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc w)
    (hL : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc L)
    (hOneW : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc oneW)
    (hScrW : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc scrW)
    (hBlk : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc blkBase)
    (hStages : PolyCompP ea Results.PerfectCompletenessQPCP.rawEnc stages) :
    PolyCompP ea Results.PerfectCompletenessQPCP.rawEnc
      (fun x => Results.PerfectCompletenessQPCP.dummyTrialRaw q (w x) (L x) (oneW x) (scrW x)
        (blkBase x) (stages x)) := by
  rcases hw with ⟨cw⟩; rcases hL with ⟨cL⟩; rcases hOneW with ⟨c1⟩
  rcases hScrW with ⟨cs⟩; rcases hBlk with ⟨cb⟩; rcases hStages with ⟨cst⟩
  exact ⟨Results.PerfectCompletenessQPCP.dummyTrialComp q cw cL c1 cs cb cst⟩

end PolyCompP

/-! ## 1. Unary Integer Division and `2 ^ Nat.clog 2` in `PolyCompP` -/

private lemma length_flatMap_range_lt :
    ∀ (n m : ℕ),
      ((List.range n).flatMap fun k =>
        if decide (k < m) then [Results.PerfectCompletenessQPCP.CircuitSym.tick] else []).length = min n m
  | 0, _ => by simp
  | n + 1, m => by
      rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_range_lt n m]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases h : n < m
      · simp only [decide_eq_true h, ↓reduceIte, List.length_singleton]
        omega
      · rw [ite_eq_right_iff.mpr fun hc => False.elim (h (of_decide_eq_true hc)), List.length_nil]
        omega

def natDivRawFn (p : ℕ × ℕ) : List Results.PerfectCompletenessQPCP.CircuitSym :=
  if decide (0 < p.2) then
    (List.range p.1).flatMap fun k =>
      if decide ((k + 1) * p.2 ≤ p.1) then [Results.PerfectCompletenessQPCP.CircuitSym.tick] else []
  else []

lemma natDivRawFn_length (p : ℕ × ℕ) : (natDivRawFn p).length = p.1 / p.2 := by
  rcases p with ⟨a, b⟩
  unfold natDivRawFn
  dsimp only
  by_cases hb : 0 < b
  · rw [ite_eq_left_iff.mpr fun h => False.elim (h (decide_eq_true hb))]
    have hcongr :
        ((List.range a).flatMap fun k =>
          if decide ((k + 1) * b ≤ a) then [Results.PerfectCompletenessQPCP.CircuitSym.tick] else []) =
        ((List.range a).flatMap fun k =>
          if decide (k < a / b) then [Results.PerfectCompletenessQPCP.CircuitSym.tick] else []) := by
      refine List.flatMap_congr fun k _ => ?_
      have hiff : ((k + 1) * b ≤ a) ↔ (k < a / b) :=
        (Nat.le_div_iff_mul_le hb).symm.trans Nat.lt_iff_add_one_le.symm
      by_cases hk : k < a / b
      · simp [hk, hiff.mpr hk]
      · have hnk : ¬ ((k + 1) * b ≤ a) := fun h => hk (hiff.mp h)
        simp [hk, hnk]
    rw [hcongr, length_flatMap_range_lt, Nat.min_eq_right (Nat.div_le_self a b)]
  · have hb0 : b = 0 := Nat.eq_zero_of_not_pos hb
    subst hb0
    simp

lemma natDivP :
    PolyCompP (Results.PerfectCompletenessQPCP.pairEnc Results.PerfectCompletenessQPCP.natEnc Results.PerfectCompletenessQPCP.natEnc)
      Results.PerfectCompletenessQPCP.natEnc (fun p => p.1 / p.2) := by
  let e0 := Results.PerfectCompletenessQPCP.pairEnc Results.PerfectCompletenessQPCP.natEnc Results.PerfectCompletenessQPCP.natEnc
  let e1 := Results.PerfectCompletenessQPCP.pairEnc e0 Results.PerfectCompletenessQPCP.natEnc
  have pA0 := PolyCompP.fst Results.PerfectCompletenessQPCP.natEnc Results.PerfectCompletenessQPCP.natEnc
  have pB0 := PolyCompP.snd Results.PerfectCompletenessQPCP.natEnc Results.PerfectCompletenessQPCP.natEnc
  have pA1 := (PolyCompP.fst e0 Results.PerfectCompletenessQPCP.natEnc).seq pA0
  have pB1 := (PolyCompP.fst e0 Results.PerfectCompletenessQPCP.natEnc).seq pB0
  have pK1 := PolyCompP.snd e0 Results.PerfectCompletenessQPCP.natEnc
  have hProd := PolyCompP.mul (PolyCompP.add pK1 (PolyCompP.const e1 Results.PerfectCompletenessQPCP.natEnc 1)) pB1
  have hCond := (PolyCompP.pair hProd pA1).seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.natLe)
  have hLoop := PolyCompP.flatMapRange pA0
    (PolyCompP.ite hCond
      (PolyCompP.const e1 Results.PerfectCompletenessQPCP.rawEnc [Results.PerfectCompletenessQPCP.CircuitSym.tick])
      (PolyCompP.const e1 Results.PerfectCompletenessQPCP.rawEnc []))
  have hRaw : PolyCompP e0 Results.PerfectCompletenessQPCP.rawEnc natDivRawFn :=
    PolyCompP.ite (pB0.seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.natIsPos))
      hLoop (PolyCompP.const e0 Results.PerfectCompletenessQPCP.rawEnc [])
  exact PolyCompP.congr natDivRawFn_length (hRaw.seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.rawLenPrim))

def pow2ClogStepBody (s : ℕ × ℕ) : ℕ × ℕ :=
  if decide (1 < s.1) then ((s.1 + 1) / 2, 2 * s.2) else s

lemma pow2Clog_iterFrom_eq :
    ∀ (m k acc : ℕ), m ≤ k →
      (Results.PerfectCompletenessQPCP.iterFrom (fun p : ℕ × (ℕ × ℕ) => pow2ClogStepBody p.2) (m, acc) k).2 =
        acc * 2 ^ Nat.clog 2 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro k acc hmk
      by_cases hm : 1 < m
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [Results.PerfectCompletenessQPCP.iterFrom_const_succ pow2ClogStepBody (m, acc) k']
        have hstep : pow2ClogStepBody (m, acc) = ((m + 1) / 2, 2 * acc) := by
          dsimp [pow2ClogStepBody]; simp [hm]
        rw [hstep]
        have hlt : (m + 1) / 2 < m := by omega
        have hle_k' : (m + 1) / 2 ≤ k' := by omega
        rw [ih ((m + 1) / 2) hlt k' (2 * acc) hle_k',
          Nat.clog_of_one_lt (by decide : 1 < 2) hm]
        simp only [show m + 2 - 1 = m + 1 by omega, pow_succ]
        ring
      · have hclog0 : Nat.clog 2 m = 0 := by
          rw [Nat.clog]; simp [hm]
        have hfix : ∀ l : ℕ,
            Results.PerfectCompletenessQPCP.iterFrom (fun p : ℕ × (ℕ × ℕ) => pow2ClogStepBody p.2) (m, acc) l = (m, acc) := by
          intro l
          induction l with
          | zero => rfl
          | succ l' ihl =>
              change pow2ClogStepBody (Results.PerfectCompletenessQPCP.iterFrom _ (m, acc) l') = (m, acc)
              rw [ihl]; dsimp [pow2ClogStepBody]; simp [hm]
        rw [hfix k, hclog0, pow_zero, mul_one]

lemma natPow2ClogP :
    PolyCompP Results.PerfectCompletenessQPCP.natEnc Results.PerfectCompletenessQPCP.natEnc
      (fun m => 2 ^ Nat.clog 2 m) := by
  let eSt := Results.PerfectCompletenessQPCP.pairEnc Results.PerfectCompletenessQPCP.natEnc Results.PerfectCompletenessQPCP.natEnc
  let pSt := Results.PerfectCompletenessQPCP.PolyComp.snd Results.PerfectCompletenessQPCP.natEnc eSt
  let pCur := pSt.seq (Results.PerfectCompletenessQPCP.PolyComp.fst Results.PerfectCompletenessQPCP.natEnc Results.PerfectCompletenessQPCP.natEnc)
  let pAcc := pSt.seq (Results.PerfectCompletenessQPCP.PolyComp.snd Results.PerfectCompletenessQPCP.natEnc Results.PerfectCompletenessQPCP.natEnc)
  let hgt1 : Results.PerfectCompletenessQPCP.PolyComp (Results.PerfectCompletenessQPCP.pairEnc Results.PerfectCompletenessQPCP.natEnc eSt)
      Results.PerfectCompletenessQPCP.boolEnc (fun p => decide (1 < p.2.1)) :=
    (Results.PerfectCompletenessQPCP.PolyComp.pair (Results.PerfectCompletenessQPCP.PolyComp.const _ Results.PerfectCompletenessQPCP.natEnc 1) pCur).seq
      Results.PerfectCompletenessQPCP.natLt
  let hstep : Results.PerfectCompletenessQPCP.PolyComp (Results.PerfectCompletenessQPCP.pairEnc Results.PerfectCompletenessQPCP.natEnc eSt)
      eSt (fun p => pow2ClogStepBody p.2) :=
    Results.PerfectCompletenessQPCP.PolyComp.ite hgt1
      (Results.PerfectCompletenessQPCP.PolyComp.pair
        ((Results.PerfectCompletenessQPCP.PolyComp.add pCur (Results.PerfectCompletenessQPCP.PolyComp.const _ Results.PerfectCompletenessQPCP.natEnc 1)).seq
          Results.PerfectCompletenessQPCP.natDiv2)
        (Results.PerfectCompletenessQPCP.PolyComp.mul (Results.PerfectCompletenessQPCP.PolyComp.const _ Results.PerfectCompletenessQPCP.natEnc 2) pAcc))
      pSt
  have hInv : ∀ (cur₀ acc₀ i : ℕ),
      let st := Results.PerfectCompletenessQPCP.iterFrom (fun p : ℕ × (ℕ × ℕ) => pow2ClogStepBody p.2) (cur₀, acc₀) i
      st.1 ≤ cur₀ ∧
      (st.1 - 1) * st.2 ≤ (cur₀ - 1) * acc₀ ∧
      st.2 ≤ acc₀ + 2 * ((cur₀ - 1) * acc₀) := by
    intro cur₀ acc₀ i
    induction i with
    | zero =>
        dsimp [Results.PerfectCompletenessQPCP.iterFrom]
        exact ⟨le_refl _, le_refl _, Nat.le_add_right _ _⟩
    | succ k ih =>
        let st := Results.PerfectCompletenessQPCP.iterFrom (fun p : ℕ × (ℕ × ℕ) => pow2ClogStepBody p.2) (cur₀, acc₀) k
        have h1 : st.1 ≤ cur₀ := ih.1
        have h2 : (st.1 - 1) * st.2 ≤ (cur₀ - 1) * acc₀ := ih.2.1
        have h3 : st.2 ≤ acc₀ + 2 * ((cur₀ - 1) * acc₀) := ih.2.2
        change (pow2ClogStepBody st).1 ≤ cur₀ ∧
          ((pow2ClogStepBody st).1 - 1) * (pow2ClogStepBody st).2 ≤ (cur₀ - 1) * acc₀ ∧
          (pow2ClogStepBody st).2 ≤ acc₀ + 2 * ((cur₀ - 1) * acc₀)
        unfold pow2ClogStepBody
        by_cases h : 1 < st.1
        · rw [ite_eq_left_iff.mpr fun hc => False.elim (hc (decide_eq_true h))]
          dsimp only
          have hhalf : ((st.1 + 1) / 2 - 1) * 2 ≤ st.1 - 1 := by omega
          have hmul1 : ((st.1 + 1) / 2 - 1) * (2 * st.2) ≤ (st.1 - 1) * st.2 := by
            calc ((st.1 + 1) / 2 - 1) * (2 * st.2)
                = (((st.1 + 1) / 2 - 1) * 2) * st.2 := (Nat.mul_assoc _ _ _).symm
              _ ≤ (st.1 - 1) * st.2 := Nat.mul_le_mul_right st.2 hhalf
          have hst2_le : st.2 ≤ (st.1 - 1) * st.2 :=
            Nat.le_mul_of_pos_left st.2 (by omega)
          refine ⟨by omega, le_trans hmul1 h2, ?_⟩
          have h2le : 2 * st.2 ≤ 2 * ((cur₀ - 1) * acc₀) :=
            Nat.mul_le_mul_left 2 (le_trans hst2_le h2)
          omega
        · rw [ite_eq_right_iff.mpr fun hc => False.elim (h (of_decide_eq_true hc))]
          exact ⟨h1, h2, h3⟩
  let pPoly : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.X + Polynomial.C 2
  have hBound : ∀ (n : ℕ) (s₀ : ℕ × ℕ) (i : ℕ), i ≤ n →
      (eSt.encode (Results.PerfectCompletenessQPCP.iterFrom (fun p : ℕ × (ℕ × ℕ) => pow2ClogStepBody p.2) s₀ i)).length ≤
        pPoly.eval (((Results.PerfectCompletenessQPCP.pairEnc Results.PerfectCompletenessQPCP.natEnc eSt).encode (n, s₀)).length) := by
    intro n ⟨cur₀, acc₀⟩ i _
    obtain ⟨hi1, _, hi3⟩ := hInv cur₀ acc₀ i
    let st := Results.PerfectCompletenessQPCP.iterFrom (fun p : ℕ × (ℕ × ℕ) => pow2ClogStepBody p.2) (cur₀, acc₀) i
    change (eSt.encode st).length ≤ pPoly.eval (((Results.PerfectCompletenessQPCP.pairEnc Results.PerfectCompletenessQPCP.natEnc eSt).encode (n, (cur₀, acc₀))).length)
    have hlen_st : (eSt.encode st).length = 2 + st.1 + st.2 := by
      dsimp [eSt, Results.PerfectCompletenessQPCP.pairEnc, Results.PerfectCompletenessQPCP.natEnc]
      simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil]
      omega
    have hlen_in : ((Results.PerfectCompletenessQPCP.pairEnc Results.PerfectCompletenessQPCP.natEnc eSt).encode (n, (cur₀, acc₀))).length =
        4 + n + cur₀ + acc₀ := by
      dsimp [eSt, Results.PerfectCompletenessQPCP.pairEnc, Results.PerfectCompletenessQPCP.natEnc]
      simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil]
      omega
    have hmul_le : (cur₀ - 1) * acc₀ ≤ cur₀ * acc₀ :=
      Nat.mul_le_mul_right acc₀ (Nat.sub_le cur₀ 1)
    rw [hlen_st, hlen_in]
    simp only [pPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  let hInit : Results.PerfectCompletenessQPCP.PolyComp Results.PerfectCompletenessQPCP.natEnc
      (Results.PerfectCompletenessQPCP.pairEnc Results.PerfectCompletenessQPCP.natEnc eSt) (fun m => (m, (m, 1))) :=
    Results.PerfectCompletenessQPCP.PolyComp.pair (Results.PerfectCompletenessQPCP.PolyComp.idComp Results.PerfectCompletenessQPCP.natEnc)
      (Results.PerfectCompletenessQPCP.PolyComp.pair (Results.PerfectCompletenessQPCP.PolyComp.idComp Results.PerfectCompletenessQPCP.natEnc)
        (Results.PerfectCompletenessQPCP.PolyComp.const Results.PerfectCompletenessQPCP.natEnc Results.PerfectCompletenessQPCP.natEnc 1))
  let hRun := (hInit.seq (Results.PerfectCompletenessQPCP.PolyComp.forLoop hstep pPoly hBound)).seq
    (Results.PerfectCompletenessQPCP.PolyComp.snd Results.PerfectCompletenessQPCP.natEnc Results.PerfectCompletenessQPCP.natEnc)
  exact ⟨Results.PerfectCompletenessQPCP.PolyComp.congr
    (fun m => by
      rw [Results.PerfectCompletenessQPCP.forLoop_eq_iterFrom, pow2Clog_iterFrom_eq m m 1 (le_refl m), one_mul])
    hRun⟩

/-! ## 2. Strong Compiler Context (`StrongCtx`) and Dynamic Wire-Offset `PolyCompP` Lemmas -/

abbrev StrongCtx : Type :=
  ((ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))) × List Results.PerfectCompletenessQPCP.CircuitSym

def strongDimsEnc : Results.PerfectCompletenessQPCP.TreeEnc (ℕ × (ℕ × ℕ)) :=
  Results.PerfectCompletenessQPCP.pairEnc Results.PerfectCompletenessQPCP.natEnc
    (Results.PerfectCompletenessQPCP.pairEnc Results.PerfectCompletenessQPCP.natEnc Results.PerfectCompletenessQPCP.natEnc)

def strongSchedEnc : Results.PerfectCompletenessQPCP.TreeEnc ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) :=
  Results.PerfectCompletenessQPCP.pairEnc
    (Results.PerfectCompletenessQPCP.pairEnc Results.PerfectCompletenessQPCP.natEnc Results.PerfectCompletenessQPCP.natEnc)
    (Results.PerfectCompletenessQPCP.pairEnc Results.PerfectCompletenessQPCP.natEnc
      (Results.PerfectCompletenessQPCP.pairEnc Results.PerfectCompletenessQPCP.natEnc Results.PerfectCompletenessQPCP.natEnc))

def strongHdrEnc : Results.PerfectCompletenessQPCP.TreeEnc ((ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))) :=
  Results.PerfectCompletenessQPCP.pairEnc strongDimsEnc strongSchedEnc

def strongCtxEnc : Results.PerfectCompletenessQPCP.TreeEnc StrongCtx :=
  Results.PerfectCompletenessQPCP.pairEnc strongHdrEnc Results.PerfectCompletenessQPCP.rawEnc

def baseSelOff (M q w L R : ℕ) : ℕ :=
  Results.PerfectCompletenessQPCP.selTotalWires M q w L R 0

abbrev sctxM (c : StrongCtx) : ℕ := c.1.1.1
abbrev sctxW (c : StrongCtx) : ℕ := c.1.1.2.1
abbrev sctxL (c : StrongCtx) : ℕ := c.1.1.2.2
abbrev sctxR0 (c : StrongCtx) : ℕ := c.1.2.1.1
abbrev sctxR (c : StrongCtx) : ℕ := c.1.2.1.2
abbrev sctxT (c : StrongCtx) : ℕ := c.1.2.2.1
abbrev sctxN (c : StrongCtx) : ℕ := c.1.2.2.2.1
abbrev sctxK (c : StrongCtx) : ℕ := c.1.2.2.2.2
abbrev sctxStages (c : StrongCtx) : List Results.PerfectCompletenessQPCP.CircuitSym := c.2

def sctxToCompCtx (c : StrongCtx) : Results.PerfectCompletenessQPCP.CompCtx :=
  ((0, (sctxM c, (sctxW c, sctxL c))), sctxStages c)

def mkStrongCtx {q : ℕ} (r₀ T N_half k_thresh : ℕ)
    (D : Results.PerfectCompletenessQPCP.GateAdaptiveVerifier q) : StrongCtx :=
  (((D.M, (D.w, D.L)), ((r₀, 2 ^ r₀), (T, (N_half, k_thresh)))),
    Results.PerfectCompletenessQPCP.stagesBlob D)

section StrongCtxProjections

variable {α : Type} {ea : Results.PerfectCompletenessQPCP.TreeEnc α} {c : α → StrongCtx}

lemma scHdr (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea strongHdrEnc (fun x => (c x).1) :=
  hc.seq (PolyCompP.fst strongHdrEnc Results.PerfectCompletenessQPCP.rawEnc)

lemma scStages (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.rawEnc (fun x => sctxStages (c x)) :=
  hc.seq (PolyCompP.snd strongHdrEnc Results.PerfectCompletenessQPCP.rawEnc)

lemma scDims (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea strongDimsEnc (fun x => (c x).1.1) :=
  (scHdr hc).seq (PolyCompP.fst strongDimsEnc strongSchedEnc)

lemma scSched (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea strongSchedEnc (fun x => (c x).1.2) :=
  (scHdr hc).seq (PolyCompP.snd strongDimsEnc strongSchedEnc)

lemma scM (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc (fun x => sctxM (c x)) :=
  (scDims hc).seq (PolyCompP.fst Results.PerfectCompletenessQPCP.natEnc _)

lemma scW (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc (fun x => sctxW (c x)) :=
  ((scDims hc).seq (PolyCompP.snd Results.PerfectCompletenessQPCP.natEnc _)).seq
    (PolyCompP.fst Results.PerfectCompletenessQPCP.natEnc Results.PerfectCompletenessQPCP.natEnc)

lemma scL (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc (fun x => sctxL (c x)) :=
  ((scDims hc).seq (PolyCompP.snd Results.PerfectCompletenessQPCP.natEnc _)).seq
    (PolyCompP.snd Results.PerfectCompletenessQPCP.natEnc Results.PerfectCompletenessQPCP.natEnc)

lemma scR0 (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc (fun x => sctxR0 (c x)) :=
  ((scSched hc).seq (PolyCompP.fst _ _)).seq
    (PolyCompP.fst Results.PerfectCompletenessQPCP.natEnc Results.PerfectCompletenessQPCP.natEnc)

lemma scR (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc (fun x => sctxR (c x)) :=
  ((scSched hc).seq (PolyCompP.fst _ _)).seq
    (PolyCompP.snd Results.PerfectCompletenessQPCP.natEnc Results.PerfectCompletenessQPCP.natEnc)

lemma scT (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc (fun x => sctxT (c x)) :=
  ((scSched hc).seq (PolyCompP.snd _ _)).seq (PolyCompP.fst Results.PerfectCompletenessQPCP.natEnc _)

lemma scN (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc (fun x => sctxN (c x)) :=
  (((scSched hc).seq (PolyCompP.snd _ _)).seq (PolyCompP.snd Results.PerfectCompletenessQPCP.natEnc _)).seq
    (PolyCompP.fst Results.PerfectCompletenessQPCP.natEnc Results.PerfectCompletenessQPCP.natEnc)

lemma scK (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc (fun x => sctxK (c x)) :=
  (((scSched hc).seq (PolyCompP.snd _ _)).seq (PolyCompP.snd Results.PerfectCompletenessQPCP.natEnc _)).seq
    (PolyCompP.snd Results.PerfectCompletenessQPCP.natEnc Results.PerfectCompletenessQPCP.natEnc)

lemma scQueryCount (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => Results.PerfectCompletenessQPCP.compiledQueryCount (sctxM (c x)) q (sctxR (c x))) :=
  (PolyCompP.pair
    (PolyCompP.mul (scR hc) (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc q))
    (scM hc)).seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.natMin)

lemma scCandCount (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => Results.PerfectCompletenessQPCP.dedupCandCount (sctxM (c x)) q (sctxR (c x))) :=
  PolyCompP.add (PolyCompP.mul (scR hc) (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc q))
    (scM hc)

lemma scDummyWidth (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => Results.PerfectCompletenessQPCP.dummyTrialWidth q (sctxW (c x)) (sctxL (c x))) :=
  let hL := scL hc
  let hw := scW hc
  PolyCompP.add
    (PolyCompP.add (PolyCompP.mul (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc q) hL)
      (PolyCompP.add (PolyCompP.add hL (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1)) hw))
    (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc (2 * q))

lemma scRoundSimWidth (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => Results.PerfectCompletenessQPCP.roundSimWidth q (sctxW (c x)) (sctxL (c x))) :=
  let hL := scL hc
  let hw := scW hc
  PolyCompP.add
    (PolyCompP.add
      (PolyCompP.add (PolyCompP.add (PolyCompP.add hL (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1)) hw)
        (PolyCompP.mul (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc q) hL))
      (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc q))
    (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1)

lemma scDedupScrWidth (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => Results.PerfectCompletenessQPCP.dedupScratchWidth (sctxM (c x)) q (sctxL (c x)) (sctxR (c x))) :=
  let hq' := scQueryCount q hc
  let hC := scCandCount q hc
  let hL := scL hc
  let hC1 := PolyCompP.add hC (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1)
  PolyCompP.add
    (PolyCompP.add
      (PolyCompP.add
        (PolyCompP.add
          (PolyCompP.add
            (PolyCompP.add (PolyCompP.mul hC hL) (PolyCompP.mul hC hC))
            hC)
          (PolyCompP.mul hC1 hC1))
        (PolyCompP.mul hC hq'))
      (PolyCompP.add (PolyCompP.mul (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 2) hL)
        (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1)))
    hC1

lemma scVerifyScrWidth0 (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => Results.PerfectCompletenessQPCP.verifyScratchWidth q (sctxW (c x)) (sctxL (c x)) (sctxR (c x)) 0) :=
  let hT := PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 0
  let hL := scL hc
  let hw := scW hc
  let h1 := PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1
  let hT1 := PolyCompP.add hT h1
  let hqL := PolyCompP.mul (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc q) hL
  PolyCompP.add
    (PolyCompP.add
      (PolyCompP.add
        (PolyCompP.add
          (PolyCompP.add
            (PolyCompP.add
              (PolyCompP.add hT (PolyCompP.mul hT1 hT1))
              hT)
            (PolyCompP.add (PolyCompP.mul (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 2) hqL) h1))
          h1)
        (PolyCompP.add
          (PolyCompP.add (PolyCompP.add (PolyCompP.add hL h1) hw) hqL)
          h1))
      h1)
    (PolyCompP.add (scR hc) h1)

lemma scBaseWorkspaceWidth (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => Results.PerfectCompletenessQPCP.compiledWorkspaceWidth (sctxM (c x)) q (sctxW (c x))
        (sctxL (c x)) (sctxR (c x)) 0) :=
  let hDum := scDummyWidth q hc
  let hR := scR hc
  let h0 := PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 0
  PolyCompP.add
    (PolyCompP.add
      (PolyCompP.add
        (PolyCompP.add
          (PolyCompP.add (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 2)
            (PolyCompP.mul hR hDum))
          (scDedupScrWidth q hc))
        (PolyCompP.mul (PolyCompP.mul hR h0) hDum))
      (PolyCompP.mul hR (scRoundSimWidth q hc)))
    (scVerifyScrWidth0 q hc)

lemma scBaseSelWires (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => baseSelOff (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x))) :=
  PolyCompP.congr (fun _ => rfl)
    (PolyCompP.add
      (PolyCompP.add (PolyCompP.mul (scQueryCount q hc) (scL hc))
        (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1))
      (scBaseWorkspaceWidth q hc))

lemma scMwWorkWidth (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => mwWorkWidth q (sctxW (c x)) (sctxL (c x)) (sctxR0 (c x)) (sctxT (c x))) :=
  let hT := scT hc
  PolyCompP.add
    (PolyCompP.add
      (PolyCompP.add
        (PolyCompP.add
          (PolyCompP.add (scR0 hc) (PolyCompP.mul hT (scDummyWidth q hc)))
          hT)
        hT)
      (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1))
    (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc (2 * q))

lemma scMwCleanScrWidth (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => mwCleanScrWidth q (sctxW (c x)) (sctxL (c x)) (sctxR0 (c x)) (sctxT (c x))) :=
  let h1 := PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1
  let h2 := PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 2
  let hL := scL hc
  let hqL := PolyCompP.mul (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc q) hL
  PolyCompP.add
    (PolyCompP.add
      (PolyCompP.add
        (PolyCompP.add
          (PolyCompP.add
            (PolyCompP.add
              (PolyCompP.add (PolyCompP.add (scR0 hc) h1) hqL)
              (PolyCompP.add (PolyCompP.mul h2 hqL) h1))
            (PolyCompP.add (scT hc) h1))
          (PolyCompP.add (PolyCompP.mul h2 hL) h1))
        h1)
      (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc (2 * q + 1)))
    (PolyCompP.add (scMwWorkWidth q hc) h1)

lemma scMwDeferredWidth (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc (fun x => mwDeferredWidth (sctxN (c x))) :=
  let hm := PolyCompP.mul (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 2) (scN hc)
  let hm1 := PolyCompP.add hm (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1)
  PolyCompP.add (PolyCompP.add hm hm) (PolyCompP.mul hm1 hm1)

lemma scExtraStrongWidth (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => extraStrongWidth q (sctxW (c x)) (sctxL (c x))
        (sctxR0 (c x)) (sctxT (c x)) (sctxN (c x))) :=
  PolyCompP.add
    (PolyCompP.add (scMwWorkWidth q hc) (scMwCleanScrWidth q hc))
    (scMwDeferredWidth hc)

lemma scStrongWorkspaceWidth (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => Results.PerfectCompletenessQPCP.compiledWorkspaceWidth (sctxM (c x)) q (sctxW (c x))
        (sctxL (c x)) (sctxR (c x)) 0 +
        extraStrongWidth q (sctxW (c x)) (sctxL (c x))
          (sctxR0 (c x)) (sctxT (c x)) (sctxN (c x))) :=
  PolyCompP.add (scBaseWorkspaceWidth q hc) (scExtraStrongWidth q hc)

lemma scStrongSelTotalWires (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => Results.PerfectCompletenessQPCP.compiledQueryCount (sctxM (c x)) q (sctxR (c x)) *
        sctxL (c x) + 1 +
        (Results.PerfectCompletenessQPCP.compiledWorkspaceWidth (sctxM (c x)) q (sctxW (c x))
          (sctxL (c x)) (sctxR (c x)) 0 +
          extraStrongWidth q (sctxW (c x)) (sctxL (c x))
            (sctxR0 (c x)) (sctxT (c x)) (sctxN (c x)))) :=
  PolyCompP.add
    (PolyCompP.add (PolyCompP.mul (scQueryCount q hc) (scL hc))
      (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1))
    (scStrongWorkspaceWidth q hc)

lemma scOffNAOut (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => Results.PerfectCompletenessQPCP.offNAOut (sctxM (c x)) q (sctxL (c x)) (sctxR (c x))) :=
  PolyCompP.mul (scQueryCount q hc) (scL hc)

lemma scOffCtrlConsts (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => Results.PerfectCompletenessQPCP.offCtrlConsts (sctxM (c x)) q (sctxL (c x)) (sctxR (c x))) :=
  PolyCompP.add (scOffNAOut q hc) (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1)

lemma scScrWire (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => Results.PerfectCompletenessQPCP.offCtrlConsts (sctxM (c x)) q (sctxL (c x)) (sctxR (c x)) + 1) :=
  PolyCompP.add (scOffCtrlConsts q hc) (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1)

lemma scOffSelDummy (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => Results.PerfectCompletenessQPCP.offSelDummy (sctxM (c x)) q (sctxL (c x)) (sctxR (c x))) :=
  PolyCompP.add (scOffCtrlConsts q hc) (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 2)

lemma scOffCand (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => Results.PerfectCompletenessQPCP.offCand (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x))) :=
  PolyCompP.add (scOffSelDummy q hc) (PolyCompP.mul (scR hc) (scDummyWidth q hc))

lemma scOffDupPair (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => Results.PerfectCompletenessQPCP.offDupPair (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x))) :=
  PolyCompP.add (scOffCand q hc) (PolyCompP.mul (scCandCount q hc) (scL hc))

lemma scOffIsUnique (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => Results.PerfectCompletenessQPCP.offIsUnique (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x))) :=
  let hC := scCandCount q hc
  PolyCompP.add (scOffDupPair q hc) (PolyCompP.mul hC hC)

lemma scOffDedupDP (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => Results.PerfectCompletenessQPCP.offDedupDP (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x))) :=
  PolyCompP.add (scOffIsUnique q hc) (scCandCount q hc)

lemma scOffWriteMatch (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => Results.PerfectCompletenessQPCP.offWriteMatch (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x))) :=
  let hC1 := PolyCompP.add (scCandCount q hc) (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1)
  PolyCompP.add (scOffDedupDP q hc) (PolyCompP.mul hC1 hC1)

lemma scOffEqScrL (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => Results.PerfectCompletenessQPCP.offEqScrL (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x))) :=
  PolyCompP.add (scOffWriteMatch q hc)
    (PolyCompP.mul (scCandCount q hc) (scQueryCount q hc))

lemma scOffPrefScrC (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => Results.PerfectCompletenessQPCP.offPrefScrC (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x))) :=
  PolyCompP.add (scOffEqScrL q hc)
    (PolyCompP.add (PolyCompP.mul (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 2) (scL hc))
      (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1))

lemma scOffMwWork (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => baseSelOff (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x))) :=
  scBaseSelWires q hc

lemma scOffMwIdx (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => baseSelOff (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x))) :=
  scOffMwWork q hc

lemma scOffMwTrials (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => baseSelOff (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x)) +
        sctxR0 (c x)) :=
  PolyCompP.add (scOffMwIdx q hc) (scR0 hc)

lemma scOffMwPathHit (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => baseSelOff (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x)) +
        sctxR0 (c x) +
        sctxT (c x) * Results.PerfectCompletenessQPCP.dummyTrialWidth q (sctxW (c x)) (sctxL (c x))) :=
  PolyCompP.add (scOffMwTrials q hc) (PolyCompP.mul (scT hc) (scDummyWidth q hc))

lemma scOffMwFirstHit (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => baseSelOff (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x)) +
        sctxR0 (c x) +
        sctxT (c x) * Results.PerfectCompletenessQPCP.dummyTrialWidth q (sctxW (c x)) (sctxL (c x)) +
        sctxT (c x)) :=
  PolyCompP.add (scOffMwPathHit q hc) (scT hc)

lemma scOffMwGoodAcc (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => baseSelOff (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x)) +
        sctxR0 (c x) +
        sctxT (c x) * Results.PerfectCompletenessQPCP.dummyTrialWidth q (sctxW (c x)) (sctxL (c x)) +
        sctxT (c x) + sctxT (c x)) :=
  PolyCompP.add (scOffMwFirstHit q hc) (scT hc)

lemma scOffMwActBell (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => baseSelOff (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x)) +
        sctxR0 (c x) +
        sctxT (c x) * Results.PerfectCompletenessQPCP.dummyTrialWidth q (sctxW (c x)) (sctxL (c x)) +
        sctxT (c x) + sctxT (c x) + 1) :=
  PolyCompP.add (scOffMwGoodAcc q hc) (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1)

lemma scOffCleanScr (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => baseSelOff (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x)) +
        mwWorkWidth q (sctxW (c x)) (sctxL (c x)) (sctxR0 (c x)) (sctxT (c x))) :=
  PolyCompP.add (scOffMwWork q hc) (scMwWorkWidth q hc)

lemma scOffScrPrefR0 (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => baseSelOff (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x)) +
        mwWorkWidth q (sctxW (c x)) (sctxL (c x)) (sctxR0 (c x)) (sctxT (c x))) :=
  scOffCleanScr q hc

lemma scOffScrCurPath (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => baseSelOff (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x)) +
        mwWorkWidth q (sctxW (c x)) (sctxL (c x)) (sctxR0 (c x)) (sctxT (c x)) +
        (sctxR0 (c x) + 1)) :=
  PolyCompP.add (scOffScrPrefR0 q hc)
    (PolyCompP.add (scR0 hc) (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1))

lemma scOffScrEqQL (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => baseSelOff (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x)) +
        mwWorkWidth q (sctxW (c x)) (sctxL (c x)) (sctxR0 (c x)) (sctxT (c x)) +
        (sctxR0 (c x) + 1) + q * sctxL (c x)) :=
  PolyCompP.add (scOffScrCurPath q hc)
    (PolyCompP.mul (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc q) (scL hc))

lemma scOffScrPrefT (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => baseSelOff (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x)) +
        mwWorkWidth q (sctxW (c x)) (sctxL (c x)) (sctxR0 (c x)) (sctxT (c x)) +
        (sctxR0 (c x) + 1) + q * sctxL (c x) + (2 * (q * sctxL (c x)) + 1)) :=
  let hqL := PolyCompP.mul (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc q) (scL hc)
  PolyCompP.add (scOffScrEqQL q hc)
    (PolyCompP.add (PolyCompP.mul (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 2) hqL)
      (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1))

lemma scOffScrEqL (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => baseSelOff (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x)) +
        mwWorkWidth q (sctxW (c x)) (sctxL (c x)) (sctxR0 (c x)) (sctxT (c x)) +
        (sctxR0 (c x) + 1) + q * sctxL (c x) + (2 * (q * sctxL (c x)) + 1) +
        (sctxT (c x) + 1)) :=
  PolyCompP.add (scOffScrPrefT q hc)
    (PolyCompP.add (scT hc) (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1))

lemma scOffScrRouteMatch (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => baseSelOff (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x)) +
        mwWorkWidth q (sctxW (c x)) (sctxL (c x)) (sctxR0 (c x)) (sctxT (c x)) +
        (sctxR0 (c x) + 1) + q * sctxL (c x) + (2 * (q * sctxL (c x)) + 1) +
        (sctxT (c x) + 1) + (2 * sctxL (c x) + 1)) :=
  PolyCompP.add (scOffScrEqL q hc)
    (PolyCompP.add (PolyCompP.mul (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 2) (scL hc))
      (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1))

lemma scOffScrGood (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => baseSelOff (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x)) +
        mwWorkWidth q (sctxW (c x)) (sctxL (c x)) (sctxR0 (c x)) (sctxT (c x)) +
        (sctxR0 (c x) + 1) + q * sctxL (c x) + (2 * (q * sctxL (c x)) + 1) +
        (sctxT (c x) + 1) + (2 * sctxL (c x) + 1) + 1) :=
  PolyCompP.add (scOffScrRouteMatch q hc) (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1)

lemma scOffScrZero (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => baseSelOff (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x)) +
        mwWorkWidth q (sctxW (c x)) (sctxL (c x)) (sctxR0 (c x)) (sctxT (c x)) +
        (sctxR0 (c x) + 1) + q * sctxL (c x) + (2 * (q * sctxL (c x)) + 1) +
        (sctxT (c x) + 1) + (2 * sctxL (c x) + 1) + 1 + (2 * q + 1)) :=
  PolyCompP.add (scOffScrGood q hc) (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc (2 * q + 1))

lemma scOffMwDeferred (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => baseSelOff (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x)) +
        mwWorkWidth q (sctxW (c x)) (sctxL (c x)) (sctxR0 (c x)) (sctxT (c x)) +
        mwCleanScrWidth q (sctxW (c x)) (sctxL (c x)) (sctxR0 (c x)) (sctxT (c x))) :=
  PolyCompP.add (scOffCleanScr q hc) (scMwCleanScrWidth q hc)

lemma scOffMwMeas (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => baseSelOff (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x)) +
        mwWorkWidth q (sctxW (c x)) (sctxL (c x)) (sctxR0 (c x)) (sctxT (c x)) +
        mwCleanScrWidth q (sctxW (c x)) (sctxL (c x)) (sctxR0 (c x)) (sctxT (c x))) :=
  scOffMwDeferred q hc

lemma scOffMwStay (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => baseSelOff (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x)) +
        mwWorkWidth q (sctxW (c x)) (sctxL (c x)) (sctxR0 (c x)) (sctxT (c x)) +
        mwCleanScrWidth q (sctxW (c x)) (sctxL (c x)) (sctxR0 (c x)) (sctxT (c x)) +
        2 * sctxN (c x)) :=
  PolyCompP.add (scOffMwMeas q hc)
    (PolyCompP.mul (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 2) (scN hc))

lemma scOffMwDP (q : ℕ) (hc : PolyCompP ea strongCtxEnc c) :
    PolyCompP ea Results.PerfectCompletenessQPCP.natEnc
      (fun x => baseSelOff (sctxM (c x)) q (sctxW (c x)) (sctxL (c x)) (sctxR (c x)) +
        mwWorkWidth q (sctxW (c x)) (sctxL (c x)) (sctxR0 (c x)) (sctxT (c x)) +
        mwCleanScrWidth q (sctxW (c x)) (sctxL (c x)) (sctxR0 (c x)) (sctxT (c x)) +
        2 * sctxN (c x) + 2 * sctxN (c x)) :=
  PolyCompP.add (scOffMwStay q hc)
    (PolyCompP.mul (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 2) (scN hc))

end StrongCtxProjections

/-! ## 3. Dynamic-`R` `selectTemplateStrong` Synthesis -/

private lemma ctrlUnivGate_map_val_eq {M K N : ℕ}
    (emb : Fin K ↪ Fin N) (hemb : ∀ i : Fin K, (emb i).val = i.val)
    (ctrl : Fin K) (scr : Fin K) (hcs : ctrl ≠ scr)
    (wires : Fin M ↪ Fin K) (hcw : ∀ i, wires i ≠ ctrl) (hscr : ∀ i, wires i ≠ scr)
    (g : Results.PerfectCompletenessQPCP.UnivGate M) :
    (Results.PerfectCompletenessQPCP.ctrlUnivGate (emb ctrl) (emb scr) (fun h => hcs (emb.injective h))
      (wires.trans emb) (fun i h => hcw i (emb.injective h))
      (fun i h => hscr i (emb.injective h)) g).flatMap Results.PerfectCompletenessQPCP.encodeUnivGate =
    (Results.PerfectCompletenessQPCP.ctrlUnivGate ctrl scr hcs wires hcw hscr g).flatMap
      Results.PerfectCompletenessQPCP.encodeUnivGate := by
  cases g <;>
    simp only [Results.PerfectCompletenessQPCP.ctrlUnivGate, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Function.Embedding.trans_apply, Results.PerfectCompletenessQPCP.encodeUnivGate, hemb]

private lemma encExpand_mapTemplateCircuit_val_eq {q K N : ℕ}
    (D : Results.PerfectCompletenessQPCP.GateAdaptiveVerifier q) (emb : Fin K ↪ Fin N)
    (hemb : ∀ i : Fin K, (emb i).val = i.val)
    (scr : Fin K) (C : Results.PerfectCompletenessQPCP.TemplateCircuit q D.L D.w K) :
    Results.PerfectCompletenessQPCP.encExpand D (emb scr) (Results.PerfectCompletenessQPCP.mapTemplateCircuit emb C) =
      Results.PerfectCompletenessQPCP.encExpand D scr C := by
  induction C with
  | nil => rfl
  | cons g rest ih =>
      have hcons1 : Results.PerfectCompletenessQPCP.mapTemplateCircuit emb (g :: rest) =
          [Results.PerfectCompletenessQPCP.mapTemplateStep emb g] ++
            Results.PerfectCompletenessQPCP.mapTemplateCircuit emb rest := rfl
      have hcons2 : (g :: rest : Results.PerfectCompletenessQPCP.TemplateCircuit q D.L D.w K) =
          [g] ++ rest := rfl
      rw [hcons1, hcons2, Results.PerfectCompletenessQPCP.encExpand_append,
        Results.PerfectCompletenessQPCP.encExpand_append, ih]
      congr 1
      cases g with
      | hadamard a =>
          dsimp only [Results.PerfectCompletenessQPCP.mapTemplateStep]
          rw [Results.PerfectCompletenessQPCP.encExpand_hadamard,
            Results.PerfectCompletenessQPCP.encExpand_hadamard, hemb]
      | pauliX a =>
          dsimp only [Results.PerfectCompletenessQPCP.mapTemplateStep]
          rw [Results.PerfectCompletenessQPCP.encExpand_pauliX,
            Results.PerfectCompletenessQPCP.encExpand_pauliX, hemb]
      | pauliZ a =>
          dsimp only [Results.PerfectCompletenessQPCP.mapTemplateStep]
          rw [Results.PerfectCompletenessQPCP.encExpand_pauliZ,
            Results.PerfectCompletenessQPCP.encExpand_pauliZ, hemb]
      | cnot c t _ =>
          dsimp only [Results.PerfectCompletenessQPCP.mapTemplateStep]
          rw [Results.PerfectCompletenessQPCP.encExpand_cnot,
            Results.PerfectCompletenessQPCP.encExpand_cnot, hemb, hemb]
      | toffoli a b t _ _ _ =>
          dsimp only [Results.PerfectCompletenessQPCP.mapTemplateStep]
          rw [Results.PerfectCompletenessQPCP.encExpand_toffoli,
            Results.PerfectCompletenessQPCP.encExpand_toffoli, hemb, hemb, hemb]
      | ctrlStage t inv ctrl wires hcw =>
          unfold Results.PerfectCompletenessQPCP.mapTemplateStep Results.PerfectCompletenessQPCP.encExpand
            Results.PerfectCompletenessQPCP.expandTemplateCircuitToUniv
            Results.PerfectCompletenessQPCP.expandTemplateStepToUniv
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          by_cases h1 : ctrl ≠ scr
          · have h1' : emb ctrl ≠ emb scr := fun h => h1 (emb.injective h)
            rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h1')]
            by_cases h2 : ∀ i, wires i ≠ scr
            · have h2' : ∀ i, (wires.trans emb) i ≠ emb scr :=
                fun i h => h2 i (emb.injective h)
              rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h2')]
              let G := if inv then Results.PerfectCompletenessQPCP.invertUnivCircuit (D.stageGates t)
                else D.stageGates t
              change (Results.PerfectCompletenessQPCP.ctrlUnivCircuit (emb ctrl) (emb scr) h1'
                  (wires.trans emb) _ h2' G).flatMap Results.PerfectCompletenessQPCP.encodeUnivGate =
                (Results.PerfectCompletenessQPCP.ctrlUnivCircuit ctrl scr h1 wires hcw h2 G).flatMap
                  Results.PerfectCompletenessQPCP.encodeUnivGate
              unfold Results.PerfectCompletenessQPCP.ctrlUnivCircuit
              simp only [List.flatMap_assoc]
              refine List.flatMap_congr fun ug _ =>
                ctrlUnivGate_map_val_eq emb hemb ctrl scr h1 wires hcw h2 ug
            · have h2' : ¬ (∀ i, (wires.trans emb) i ≠ emb scr) :=
                fun h => h2 fun i hi => h i (by simp [hi])
              rw [dite_eq_right_iff.mpr fun h => False.elim (h2 h),
                  dite_eq_right_iff.mpr fun h => False.elim (h2' h)]; rfl
          · have h1' : ¬ (emb ctrl ≠ emb scr) := fun h => h1 fun hc => h (congrArg emb hc)
            rw [dite_eq_right_iff.mpr fun h => False.elim (h1 h),
                dite_eq_right_iff.mpr fun h => False.elim (h1' h)]; rfl

lemma dedupCandPrepStrongCompP (q : ℕ) :
    PolyCompP strongCtxEnc Results.PerfectCompletenessQPCP.rawEnc
      (fun c => Results.PerfectCompletenessQPCP.dedupCandPrepRaw q (sctxR c) (sctxToCompCtx c)) := by
  let e0 := strongCtxEnc
  let e1 := Results.PerfectCompletenessQPCP.pairEnc e0 Results.PerfectCompletenessQPCP.natEnc
  let e2 := Results.PerfectCompletenessQPCP.pairEnc e1 Results.PerfectCompletenessQPCP.natEnc
  let e3 := Results.PerfectCompletenessQPCP.pairEnc e2 Results.PerfectCompletenessQPCP.natEnc
  have hc0 := PolyCompP.idComp e0
  have hc1 := PolyCompP.fst e0 Results.PerfectCompletenessQPCP.natEnc
  have hc2 := (PolyCompP.fst e1 Results.PerfectCompletenessQPCP.natEnc).seq hc1
  have hc3 := (PolyCompP.fst e2 Results.PerfectCompletenessQPCP.natEnc).seq hc2
  have pR3 := ((PolyCompP.fst e2 Results.PerfectCompletenessQPCP.natEnc).seq
    (PolyCompP.fst e1 Results.PerfectCompletenessQPCP.natEnc)).seq
    (PolyCompP.snd e0 Results.PerfectCompletenessQPCP.natEnc)
  have pS3 := (PolyCompP.fst e2 Results.PerfectCompletenessQPCP.natEnc).seq
    (PolyCompP.snd e1 Results.PerfectCompletenessQPCP.natEnc)
  have pBit3 := PolyCompP.snd e2 Results.PerfectCompletenessQPCP.natEnc
  have hL3 := scL hc3
  have hCopyBody :=
    PolyCompP.gate2 .opCNOT
      (PolyCompP.add (scOffSelDummy q hc3)
        (PolyCompP.add (PolyCompP.mul pR3 (scDummyWidth q hc3))
          (PolyCompP.add (PolyCompP.mul pS3 hL3) pBit3)))
      (PolyCompP.add (scOffCand q hc3)
        (PolyCompP.add
          (PolyCompP.mul
            (PolyCompP.add (PolyCompP.mul pR3 (PolyCompP.const e3 Results.PerfectCompletenessQPCP.natEnc q)) pS3)
            hL3)
          pBit3))
  have hCopy :=
    PolyCompP.flatMapRange (scR hc0)
      (PolyCompP.flatMapRange (PolyCompP.const e1 Results.PerfectCompletenessQPCP.natEnc q)
        (PolyCompP.flatMapRange (scL hc2) hCopyBody))
  have pM2 := (PolyCompP.fst e1 Results.PerfectCompletenessQPCP.natEnc).seq
    (PolyCompP.snd e0 Results.PerfectCompletenessQPCP.natEnc)
  have pBit2 := PolyCompP.snd e1 Results.PerfectCompletenessQPCP.natEnc
  have hL2 := scL hc2
  have hPadBody :=
    PolyCompP.ite ((PolyCompP.pair pM2 pBit2).seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.natTestBit))
      (PolyCompP.gate1 .opX
        (PolyCompP.add (scOffCand q hc2)
          (PolyCompP.add
            (PolyCompP.mul
              (PolyCompP.add (PolyCompP.mul (scR hc2)
                (PolyCompP.const e2 Results.PerfectCompletenessQPCP.natEnc q)) pM2) hL2)
            pBit2)))
      (PolyCompP.const e2 Results.PerfectCompletenessQPCP.rawEnc [])
  have hPad := PolyCompP.flatMapRange (scM hc0) (PolyCompP.flatMapRange (scL hc1) hPadBody)
  exact PolyCompP.appendRaw hCopy hPad

lemma dedupDupPairStrongCompP (q : ℕ) :
    PolyCompP strongCtxEnc Results.PerfectCompletenessQPCP.rawEnc
      (fun c => Results.PerfectCompletenessQPCP.dedupDupPairRaw q (sctxR c) (sctxToCompCtx c)) := by
  let e0 := strongCtxEnc
  let e1 := Results.PerfectCompletenessQPCP.pairEnc e0 Results.PerfectCompletenessQPCP.natEnc
  let e2 := Results.PerfectCompletenessQPCP.pairEnc e1 Results.PerfectCompletenessQPCP.natEnc
  have hc0 := PolyCompP.idComp e0
  have hc1 := PolyCompP.fst e0 Results.PerfectCompletenessQPCP.natEnc
  have hc2 := (PolyCompP.fst e1 Results.PerfectCompletenessQPCP.natEnc).seq hc1
  have pI2 := (PolyCompP.fst e1 Results.PerfectCompletenessQPCP.natEnc).seq
    (PolyCompP.snd e0 Results.PerfectCompletenessQPCP.natEnc)
  have pJ2 := PolyCompP.snd e1 Results.PerfectCompletenessQPCP.natEnc
  have hL2 := scL hc2
  have hCand2 := scOffCand q hc2
  have hC2 := scCandCount q hc2
  have hEq := PolyCompP.eqBitBlock hL2
    (PolyCompP.add hCand2 (PolyCompP.mul pI2 hL2))
    (PolyCompP.add hCand2 (PolyCompP.mul pJ2 hL2))
    (scOffEqScrL q hc2)
    (PolyCompP.add (scOffDupPair q hc2) (PolyCompP.add (PolyCompP.mul pI2 hC2) pJ2))
  have hBody := PolyCompP.ite ((PolyCompP.pair pJ2 pI2).seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.natLt))
    hEq (PolyCompP.const e2 Results.PerfectCompletenessQPCP.rawEnc [])
  exact PolyCompP.flatMapRange (scCandCount q hc0)
    (PolyCompP.flatMapRange (scCandCount q hc1) hBody)

lemma dedupIsUniqueStrongCompP (q : ℕ) :
    PolyCompP strongCtxEnc Results.PerfectCompletenessQPCP.rawEnc
      (fun c => Results.PerfectCompletenessQPCP.dedupIsUniqueRaw q (sctxR c) (sctxToCompCtx c)) := by
  let e0 := strongCtxEnc
  have hc0 := PolyCompP.idComp e0
  have hc1 := PolyCompP.fst e0 Results.PerfectCompletenessQPCP.natEnc
  have pI1 := PolyCompP.snd e0 Results.PerfectCompletenessQPCP.natEnc
  have hC1 := scCandCount q hc1
  have hPref1 := scOffPrefScrC q hc1
  have hBase1 := PolyCompP.add (scOffDupPair q hc1) (PolyCompP.mul pI1 hC1)
  have hPm := PolyCompP.prefixMatchLinear false hC1 hBase1 hPref1
  have hMid := PolyCompP.gate2 .opCNOT (PolyCompP.add hPref1 hC1)
    (PolyCompP.add (scOffIsUnique q hc1) pI1)
  refine PolyCompP.congr (fun c => ?_)
    (PolyCompP.flatMapRange (scCandCount q hc0) (PolyCompP.conjRevRaw hPm hMid))
  dsimp only [Results.PerfectCompletenessQPCP.dedupIsUniqueRaw, sctxToCompCtx,
    Results.PerfectCompletenessQPCP.ctxM, Results.PerfectCompletenessQPCP.ctxW, Results.PerfectCompletenessQPCP.ctxL,
    id_eq]
  refine List.flatMap_congr fun i _ => ?_
  have hfun : (fun j => (Results.PerfectCompletenessQPCP.offDupPair (sctxM c) q (sctxW c) (sctxL c) (sctxR c) +
      i * Results.PerfectCompletenessQPCP.dedupCandCount (sctxM c) q (sctxR c)) + j) =
    (fun j => Results.PerfectCompletenessQPCP.offDupPair (sctxM c) q (sctxW c) (sctxL c) (sctxR c) +
      (i * Results.PerfectCompletenessQPCP.dedupCandCount (sctxM c) q (sctxR c) + j)) := by
    funext j; exact Nat.add_assoc _ _ _
  rw [hfun]

lemma dedupWriteMatchStrongCompP (q : ℕ) :
    PolyCompP strongCtxEnc Results.PerfectCompletenessQPCP.rawEnc
      (fun c => Results.PerfectCompletenessQPCP.dedupWriteMatchRaw q (sctxR c) (sctxToCompCtx c)) := by
  let e0 := strongCtxEnc
  let e1 := Results.PerfectCompletenessQPCP.pairEnc e0 Results.PerfectCompletenessQPCP.natEnc
  let e2 := Results.PerfectCompletenessQPCP.pairEnc e1 Results.PerfectCompletenessQPCP.natEnc
  have hc0 := PolyCompP.idComp e0
  have hc1 := PolyCompP.fst e0 Results.PerfectCompletenessQPCP.natEnc
  have hc2 := (PolyCompP.fst e1 Results.PerfectCompletenessQPCP.natEnc).seq hc1
  have pI2 := (PolyCompP.fst e1 Results.PerfectCompletenessQPCP.natEnc).seq
    (PolyCompP.snd e0 Results.PerfectCompletenessQPCP.natEnc)
  have pA2 := PolyCompP.snd e1 Results.PerfectCompletenessQPCP.natEnc
  have hC1_2 := PolyCompP.add (scCandCount q hc2) (PolyCompP.const e2 Results.PerfectCompletenessQPCP.natEnc 1)
  have hq'2 := scQueryCount q hc2
  exact PolyCompP.flatMapRange (scCandCount q hc0)
    (PolyCompP.flatMapRange (scQueryCount q hc1)
      (PolyCompP.gate3 .opToffoli
        (PolyCompP.add (scOffIsUnique q hc2) pI2)
        (PolyCompP.add (scOffDedupDP q hc2) (PolyCompP.add (PolyCompP.mul pI2 hC1_2) pA2))
        (PolyCompP.add (scOffWriteMatch q hc2) (PolyCompP.add (PolyCompP.mul pI2 hq'2) pA2))))

lemma dedupCopyStrongCompP (q : ℕ) :
    PolyCompP strongCtxEnc Results.PerfectCompletenessQPCP.rawEnc
      (fun c => Results.PerfectCompletenessQPCP.dedupCopyRaw q (sctxR c) (sctxToCompCtx c)) := by
  let e0 := strongCtxEnc
  let e1 := Results.PerfectCompletenessQPCP.pairEnc e0 Results.PerfectCompletenessQPCP.natEnc
  let e2 := Results.PerfectCompletenessQPCP.pairEnc e1 Results.PerfectCompletenessQPCP.natEnc
  have hc0 := PolyCompP.idComp e0
  have hc1 := PolyCompP.fst e0 Results.PerfectCompletenessQPCP.natEnc
  have hc2 := (PolyCompP.fst e1 Results.PerfectCompletenessQPCP.natEnc).seq hc1
  have hc3 := (PolyCompP.fst e2 Results.PerfectCompletenessQPCP.natEnc).seq hc2
  have pI3 := ((PolyCompP.fst e2 Results.PerfectCompletenessQPCP.natEnc).seq
    (PolyCompP.fst e1 Results.PerfectCompletenessQPCP.natEnc)).seq
    (PolyCompP.snd e0 Results.PerfectCompletenessQPCP.natEnc)
  have pA3 := (PolyCompP.fst e2 Results.PerfectCompletenessQPCP.natEnc).seq
    (PolyCompP.snd e1 Results.PerfectCompletenessQPCP.natEnc)
  have pBit3 := PolyCompP.snd e2 Results.PerfectCompletenessQPCP.natEnc
  have hL3 := scL hc3
  have hq'3 := scQueryCount q hc3
  exact PolyCompP.flatMapRange (scCandCount q hc0)
    (PolyCompP.flatMapRange (scQueryCount q hc1)
      (PolyCompP.flatMapRange (scL hc2)
        (PolyCompP.gate3 .opToffoli
          (PolyCompP.add (scOffWriteMatch q hc3) (PolyCompP.add (PolyCompP.mul pI3 hq'3) pA3))
          (PolyCompP.add (scOffCand q hc3) (PolyCompP.add (PolyCompP.mul pI3 hL3) pBit3))
          (PolyCompP.add (PolyCompP.mul pA3 hL3) pBit3))))

lemma selectGatesStrongCompP (q : ℕ) :
    PolyCompP strongCtxEnc Results.PerfectCompletenessQPCP.rawEnc
      (fun c => Results.PerfectCompletenessQPCP.selectGatesRaw q (sctxR c) (sctxToCompCtx c)) := by
  let e0 := strongCtxEnc
  have hc0 := PolyCompP.idComp e0
  have hc1 := PolyCompP.fst e0 Results.PerfectCompletenessQPCP.natEnc
  have pR1 := PolyCompP.snd e0 Results.PerfectCompletenessQPCP.natEnc
  have hOne0 := scOffCtrlConsts q hc0
  have hDummies := PolyCompP.flatMapRange (scR hc0)
    (PolyCompP.dummyTrial q (scW hc1) (scL hc1)
      (scOffCtrlConsts q hc1) (scScrWire q hc1)
      (PolyCompP.add (scOffSelDummy q hc1) (PolyCompP.mul pR1 (scDummyWidth q hc1)))
      (scStages hc1))
  have hPop := PolyCompP.oneHotCount (scCandCount q hc0)
    (scOffIsUnique q hc0) (scOffDedupDP q hc0)
  have hDedupComp :=
    PolyCompP.appendRaw
      (PolyCompP.appendRaw
        (PolyCompP.appendRaw
          (PolyCompP.appendRaw (dedupCandPrepStrongCompP q) (dedupDupPairStrongCompP q))
          (dedupIsUniqueStrongCompP q))
        hPop)
      (dedupWriteMatchStrongCompP q)
  have hDedupPad := PolyCompP.conjRevRaw hDedupComp (dedupCopyStrongCompP q)
  exact PolyCompP.appendRaw
    (PolyCompP.appendRaw
      (PolyCompP.appendRaw (PolyCompP.gate1 .opX hOne0) hDummies)
      hDedupPad)
    (PolyCompP.gate1 .opX hOne0)

theorem selectGatesStrongRaw_spec {q r₀ T N_half k_thresh : ℕ}
    (D : Results.PerfectCompletenessQPCP.GateAdaptiveVerifier q) :
    Results.PerfectCompletenessQPCP.selectGatesRaw q (2 ^ r₀)
      (sctxToCompCtx (mkStrongCtx r₀ T N_half k_thresh D)) =
      ((compilePCGateStrong r₀ T N_half k_thresh D).selectGates).flatMap
        Results.PerfectCompletenessQPCP.encodeUnivGate := by
  have hctx : sctxToCompCtx (mkStrongCtx r₀ T N_half k_thresh D) =
      Results.PerfectCompletenessQPCP.mkCompCtx 0 D := rfl
  rw [hctx, Results.PerfectCompletenessQPCP.selectGatesRaw_spec (R := 2 ^ r₀) (T := 0) D]
  change Results.PerfectCompletenessQPCP.encExpand D
      (Results.PerfectCompletenessQPCP.selCtrlScratchWire D.M q D.w D.L (2 ^ r₀) 0)
      (Results.PerfectCompletenessQPCP.selectTemplate D.M q D.w D.L (2 ^ r₀) 0) =
    Results.PerfectCompletenessQPCP.encExpand D (strongSelCtrlScratchWire D.M q D.w D.L r₀ T N_half)
      (selectTemplateStrong D.M q D.w D.L r₀ T N_half)
  unfold selectTemplateStrong strongSelCtrlScratchWire
  exact (encExpand_mapTemplateCircuit_val_eq D
    (embBaseToStrongSel D.M q D.w D.L r₀ T N_half) (fun _ => rfl)
    (Results.PerfectCompletenessQPCP.selCtrlScratchWire D.M q D.w D.L (2 ^ r₀) 0)
    (Results.PerfectCompletenessQPCP.selectTemplate D.M q D.w D.L (2 ^ r₀) 0)).symm

/-! ## 4. Dynamic `verifyTemplateStrong` Synthesis -/

def fullDummyTrialRaw (q w L oneW scrW blkBase : ℕ)
    (stages : List Results.PerfectCompletenessQPCP.CircuitSym) :
    List Results.PerfectCompletenessQPCP.CircuitSym :=
  Results.PerfectCompletenessQPCP.dummyTrialRaw q w L oneW scrW blkBase stages ++
    Results.PerfectCompletenessQPCP.ctrlExpandRawFn
      ((oneW, (scrW, (L + 1 + w + q, (blkBase + q * L, 0)))),
        Results.PerfectCompletenessQPCP.nthStageRawFn (q, stages))

lemma fullDummyTrialCompP {α : Type} {ea : Results.PerfectCompletenessQPCP.TreeEnc α} (q : ℕ)
    {w L oneW scrW blkBase : α → ℕ}
    {stages : α → List Results.PerfectCompletenessQPCP.CircuitSym}
    (hw : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc w)
    (hL : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc L)
    (hOneW : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc oneW)
    (hScrW : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc scrW)
    (hBlk : PolyCompP ea Results.PerfectCompletenessQPCP.natEnc blkBase)
    (hStages : PolyCompP ea Results.PerfectCompletenessQPCP.rawEnc stages) :
    PolyCompP ea Results.PerfectCompletenessQPCP.rawEnc
      (fun x => fullDummyTrialRaw q (w x) (L x) (oneW x) (scrW x) (blkBase x) (stages x)) := by
  have hPre := PolyCompP.dummyTrial q hw hL hOneW hScrW hBlk hStages
  have hSplit := PolyCompP.add
    (PolyCompP.add (PolyCompP.add hL (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 1)) hw)
    (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc q)
  have hBase0 := PolyCompP.add hBlk
    (PolyCompP.mul (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc q) hL)
  have hPrm : PolyCompP ea Results.PerfectCompletenessQPCP.ctrlParamsEnc _ :=
    PolyCompP.pair hOneW
      (PolyCompP.pair hScrW
        (PolyCompP.pair hSplit
          (PolyCompP.pair hBase0 (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc 0))))
  have hStgQ := (PolyCompP.pair (PolyCompP.const ea Results.PerfectCompletenessQPCP.natEnc q) hStages).seq
    (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.nthStageRaw)
  have hLast := (PolyCompP.pair hPrm hStgQ).seq
    (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.ctrlExpandRaw)
  exact PolyCompP.appendRaw hPre hLast

lemma encExpand_fullDummyTrialCircuit {q N : ℕ} (D : Results.PerfectCompletenessQPCP.GateAdaptiveVerifier q)
    (oneW scrW : Fin N) (blk : Fin (Results.PerfectCompletenessQPCP.dummyTrialWidth q D.w D.L) ↪ Fin N)
    (hone : ∀ u, blk u ≠ oneW)
    (hcs : oneW ≠ scrW) (hscr : ∀ u, blk u ≠ scrW)
    (blkBase : ℕ) (hBlk : ∀ u, (blk u).val = blkBase + u.val) :
    Results.PerfectCompletenessQPCP.encExpand D scrW (fullDummyTrialCircuit oneW blk hone) =
      fullDummyTrialRaw q D.w D.L oneW.val scrW.val blkBase (Results.PerfectCompletenessQPCP.stagesBlob D) := by
  unfold fullDummyTrialCircuit fullDummyTrialRaw
  dsimp only
  rw [Results.PerfectCompletenessQPCP.encExpand_append,
    Results.PerfectCompletenessQPCP.encExpand_dummyTrialCircuit D oneW scrW blk hone hcs hscr blkBase hBlk]
  congr 1
  refine Results.PerfectCompletenessQPCP.encExpand_ctrlStage_false D scrW ⟨q, Nat.lt_succ_self q⟩ oneW _ _ hcs
    (fun idx => hscr _) (D.L + 1 + D.w + q) (blkBase + q * D.L) 0 fun idx => ?_
  dsimp [Results.PerfectCompletenessQPCP.affWire]
  rw [ite_eq_left_iff.mpr fun h => False.elim (h (decide_eq_true idx.isLt))]
  change (blk ⟨q * D.L + idx.val, _⟩).val = blkBase + q * D.L + idx.val
  rw [hBlk]
  dsimp
  omega

def compCurPathRaw (q : ℕ) (c : StrongCtx) : List Results.PerfectCompletenessQPCP.CircuitSym :=
  let M := sctxM c; let w := sctxW c; let L := sctxL c
  let r₀ := sctxR0 c; let R := sctxR c
  let offIdx := baseSelOff M q w L R
  let offSel := Results.PerfectCompletenessQPCP.offSelDummy M q L R
  let dum := Results.PerfectCompletenessQPCP.dummyTrialWidth q w L
  let offPrefR0 := offIdx + mwWorkWidth q w L r₀ (sctxT c)
  let offCur := offPrefR0 + (r₀ + 1)
  (List.range R).flatMap fun r =>
    let flipR := (List.range r₀).flatMap fun b =>
      if r.testBit b then Results.PerfectCompletenessQPCP.rawGate1 .opX (offIdx + b) else []
    let pmZero := Results.PerfectCompletenessQPCP.prefixMatchConstRaw r₀ (fun b => offIdx + b) false offPrefR0
    let copyR := (List.range q).flatMap fun s =>
      (List.range L).flatMap fun bit =>
        Results.PerfectCompletenessQPCP.rawGate3 .opToffoli (offPrefR0 + r₀)
          (offSel + (r * dum + (s * L + bit)))
          (offCur + (s * L + bit))
    Results.PerfectCompletenessQPCP.conjRevRawFn (flipR ++ pmZero) copyR

lemma compCurPathCompP (q : ℕ) :
    PolyCompP strongCtxEnc Results.PerfectCompletenessQPCP.rawEnc (compCurPathRaw q) := by
  let e0 := strongCtxEnc
  let e1 := Results.PerfectCompletenessQPCP.pairEnc e0 Results.PerfectCompletenessQPCP.natEnc
  let e2 := Results.PerfectCompletenessQPCP.pairEnc e1 Results.PerfectCompletenessQPCP.natEnc
  let e3 := Results.PerfectCompletenessQPCP.pairEnc e2 Results.PerfectCompletenessQPCP.natEnc
  have hc0 := PolyCompP.idComp e0
  have hc1 := PolyCompP.fst e0 Results.PerfectCompletenessQPCP.natEnc
  have pR1 := PolyCompP.snd e0 Results.PerfectCompletenessQPCP.natEnc
  have pE1_2 := PolyCompP.fst e1 Results.PerfectCompletenessQPCP.natEnc
  have hc2 := pE1_2.seq hc1
  have pR2 := pE1_2.seq pR1
  have pB2 := PolyCompP.snd e1 Results.PerfectCompletenessQPCP.natEnc
  have hOffIdx1 := scOffMwIdx q hc1
  have hIdxB2 := PolyCompP.add (pE1_2.seq hOffIdx1) pB2
  have hFlip := PolyCompP.flatMapRange (scR0 hc1)
    (PolyCompP.ite ((PolyCompP.pair pR2 pB2).seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.natTestBit))
      (PolyCompP.gate1 .opX hIdxB2)
      (PolyCompP.const e2 Results.PerfectCompletenessQPCP.rawEnc []))
  have hPm := PolyCompP.prefixMatchLinear false (scR0 hc1) hOffIdx1 (scOffScrPrefR0 q hc1)
  have hc3 := (PolyCompP.fst e2 Results.PerfectCompletenessQPCP.natEnc).seq hc2
  have pR3 := ((PolyCompP.fst e2 Results.PerfectCompletenessQPCP.natEnc).seq
    (PolyCompP.fst e1 Results.PerfectCompletenessQPCP.natEnc)).seq pR1
  have pS3 := (PolyCompP.fst e2 Results.PerfectCompletenessQPCP.natEnc).seq
    (PolyCompP.snd e1 Results.PerfectCompletenessQPCP.natEnc)
  have pBit3 := PolyCompP.snd e2 Results.PerfectCompletenessQPCP.natEnc
  have hL3 := scL hc3
  have hSLB3 := PolyCompP.add (PolyCompP.mul pS3 hL3) pBit3
  have hCopy := PolyCompP.flatMapRange (PolyCompP.const e1 Results.PerfectCompletenessQPCP.natEnc q)
    (PolyCompP.flatMapRange (scL hc2)
      (PolyCompP.gate3 .opToffoli
        (PolyCompP.add (scOffScrPrefR0 q hc3) (scR0 hc3))
        (PolyCompP.add (scOffSelDummy q hc3)
          (PolyCompP.add (PolyCompP.mul pR3 (scDummyWidth q hc3)) hSLB3))
        (PolyCompP.add (scOffScrCurPath q hc3) hSLB3)))
  exact PolyCompP.flatMapRange (scR hc0)
    (PolyCompP.conjRevRaw (PolyCompP.appendRaw hFlip hPm) hCopy)

def mwPathHitRaw (q : ℕ) (c : StrongCtx) : List Results.PerfectCompletenessQPCP.CircuitSym :=
  let M := sctxM c; let w := sctxW c; let L := sctxL c
  let r₀ := sctxR0 c; let R := sctxR c; let T := sctxT c
  let dum := Results.PerfectCompletenessQPCP.dummyTrialWidth q w L
  let offIdx := baseSelOff M q w L R
  let offTr := offIdx + r₀
  let offHit := offTr + T * dum
  let offPrefR0 := offIdx + mwWorkWidth q w L r₀ T
  let offCur := offPrefR0 + (r₀ + 1)
  let offEqQL := offCur + q * L
  (List.range T).flatMap fun t =>
    Results.PerfectCompletenessQPCP.eqBitBlockRaw (q * L) (offTr + t * dum) offCur offEqQL (offHit + t)

lemma mwPathHitCompP (q : ℕ) :
    PolyCompP strongCtxEnc Results.PerfectCompletenessQPCP.rawEnc (mwPathHitRaw q) := by
  let e0 := strongCtxEnc
  have hc0 := PolyCompP.idComp e0
  have hc1 := PolyCompP.fst e0 Results.PerfectCompletenessQPCP.natEnc
  have pT1 := PolyCompP.snd e0 Results.PerfectCompletenessQPCP.natEnc
  have hqL1 := PolyCompP.mul
    (PolyCompP.const (Results.PerfectCompletenessQPCP.pairEnc e0 Results.PerfectCompletenessQPCP.natEnc)
      Results.PerfectCompletenessQPCP.natEnc q)
    (scL hc1)
  exact PolyCompP.flatMapRange (scT hc0)
    (PolyCompP.eqBitBlock hqL1
      (PolyCompP.add (scOffMwTrials q hc1) (PolyCompP.mul pT1 (scDummyWidth q hc1)))
      (scOffScrCurPath q hc1)
      (scOffScrEqQL q hc1)
      (PolyCompP.add (scOffMwPathHit q hc1) pT1))

def mwFirstHitRaw (q : ℕ) (c : StrongCtx) : List Results.PerfectCompletenessQPCP.CircuitSym :=
  let M := sctxM c; let w := sctxW c; let L := sctxL c
  let r₀ := sctxR0 c; let R := sctxR c; let T := sctxT c
  let dum := Results.PerfectCompletenessQPCP.dummyTrialWidth q w L
  let offIdx := baseSelOff M q w L R
  let offHit := offIdx + r₀ + T * dum
  let offFirst := offHit + T
  let offPrefT := offIdx + mwWorkWidth q w L r₀ T + (r₀ + 1) + q * L + (2 * (q * L) + 1)
  (List.range T).flatMap fun t =>
    Results.PerfectCompletenessQPCP.conjRevRawFn
      (Results.PerfectCompletenessQPCP.prefixMatchConstRaw t (fun i => offHit + i) false offPrefT)
      (Results.PerfectCompletenessQPCP.rawGate3 .opToffoli (offPrefT + t) (offHit + t) (offFirst + t))

lemma mwFirstHitCompP (q : ℕ) :
    PolyCompP strongCtxEnc Results.PerfectCompletenessQPCP.rawEnc (mwFirstHitRaw q) := by
  let e0 := strongCtxEnc
  have hc0 := PolyCompP.idComp e0
  have hc1 := PolyCompP.fst e0 Results.PerfectCompletenessQPCP.natEnc
  have pT1 := PolyCompP.snd e0 Results.PerfectCompletenessQPCP.natEnc
  have hHit1 := scOffMwPathHit q hc1
  have hPm := PolyCompP.prefixMatchLinear false pT1 hHit1 (scOffScrPrefT q hc1)
  have hMid := PolyCompP.gate3 .opToffoli
    (PolyCompP.add (scOffScrPrefT q hc1) pT1)
    (PolyCompP.add hHit1 pT1)
    (PolyCompP.add (scOffMwFirstHit q hc1) pT1)
  exact PolyCompP.flatMapRange (scT hc0) (PolyCompP.conjRevRaw hPm hMid)

def mwSelectTrialRefRaw (q : ℕ) (c : StrongCtx) : List Results.PerfectCompletenessQPCP.CircuitSym :=
  let M := sctxM c; let w := sctxW c; let L := sctxL c
  let r₀ := sctxR0 c; let R := sctxR c; let T := sctxT c
  let dum := Results.PerfectCompletenessQPCP.dummyTrialWidth q w L
  let offIdx := baseSelOff M q w L R
  let offTr := offIdx + r₀
  let offFirst := offTr + T * dum + T
  let offGood := offFirst + T
  let offBell := offGood + 1
  (List.range T).flatMap fun t =>
    Results.PerfectCompletenessQPCP.rawGate3 .opToffoli (offFirst + t) (offTr + (t * dum + (q * L + L))) offGood ++
      ((List.range q).flatMap fun s =>
        Results.PerfectCompletenessQPCP.cswapRaw (offFirst + t)
          (offTr + (t * dum + (q * L + (L + 1 + w) + q + s)))
          (offBell + s))

lemma mwSelectTrialRefCompP (q : ℕ) :
    PolyCompP strongCtxEnc Results.PerfectCompletenessQPCP.rawEnc (mwSelectTrialRefRaw q) := by
  let e0 := strongCtxEnc
  let e1 := Results.PerfectCompletenessQPCP.pairEnc e0 Results.PerfectCompletenessQPCP.natEnc
  let e2 := Results.PerfectCompletenessQPCP.pairEnc e1 Results.PerfectCompletenessQPCP.natEnc
  have hc0 := PolyCompP.idComp e0
  have hc1 := PolyCompP.fst e0 Results.PerfectCompletenessQPCP.natEnc
  have pT1 := PolyCompP.snd e0 Results.PerfectCompletenessQPCP.natEnc
  have hL1 := scL hc1
  have hqL1 := PolyCompP.mul (PolyCompP.const e1 Results.PerfectCompletenessQPCP.natEnc q) hL1
  have hCopyAcc := PolyCompP.gate3 .opToffoli
    (PolyCompP.add (scOffMwFirstHit q hc1) pT1)
    (PolyCompP.add (scOffMwTrials q hc1)
      (PolyCompP.add (PolyCompP.mul pT1 (scDummyWidth q hc1)) (PolyCompP.add hqL1 hL1)))
    (scOffMwGoodAcc q hc1)
  have hc2 := (PolyCompP.fst e1 Results.PerfectCompletenessQPCP.natEnc).seq hc1
  have pT2 := (PolyCompP.fst e1 Results.PerfectCompletenessQPCP.natEnc).seq pT1
  have pS2 := PolyCompP.snd e1 Results.PerfectCompletenessQPCP.natEnc
  have hL2 := scL hc2
  have hqL2 := PolyCompP.mul (PolyCompP.const e2 Results.PerfectCompletenessQPCP.natEnc q) hL2
  have hL1w2 := PolyCompP.add
    (PolyCompP.add hL2 (PolyCompP.const e2 Results.PerfectCompletenessQPCP.natEnc 1)) (scW hc2)
  have hEnvOff2 := PolyCompP.add
    (PolyCompP.add (PolyCompP.add hqL2 hL1w2) (PolyCompP.const e2 Results.PerfectCompletenessQPCP.natEnc q)) pS2
  have hSwaps := PolyCompP.flatMapRange (PolyCompP.const e1 Results.PerfectCompletenessQPCP.natEnc q)
    (PolyCompP.cswap
      (PolyCompP.add (scOffMwFirstHit q hc2) pT2)
      (PolyCompP.add (scOffMwTrials q hc2)
        (PolyCompP.add (PolyCompP.mul pT2 (scDummyWidth q hc2)) hEnvOff2))
      (PolyCompP.add (scOffMwActBell q hc2) pS2))
  exact PolyCompP.flatMapRange (scT hc0) (PolyCompP.appendRaw hCopyAcc hSwaps)

def mwRouteProofRaw (q : ℕ) (c : StrongCtx) : List Results.PerfectCompletenessQPCP.CircuitSym :=
  let M := sctxM c; let w := sctxW c; let L := sctxL c
  let r₀ := sctxR0 c; let R := sctxR c; let T := sctxT c; let N_half := sctxN c
  let q' := Results.PerfectCompletenessQPCP.compiledQueryCount M q R
  let offIdx := baseSelOff M q w L R
  let offBell := offIdx + r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1
  let offCur := offIdx + mwWorkWidth q w L r₀ T + (r₀ + 1)
  let offEqL := offCur + q * L + (2 * (q * L) + 1) + (T + 1)
  let offRM := offEqL + (2 * L + 1)
  let offPf := q' * L + 1 +
    (Results.PerfectCompletenessQPCP.compiledWorkspaceWidth M q w L R 0 + extraStrongWidth q w L r₀ T N_half)
  (List.range q).flatMap fun s =>
    (List.range q').flatMap fun a =>
      Results.PerfectCompletenessQPCP.conjRevRawFn
        (Results.PerfectCompletenessQPCP.eqBitBlockRaw L (offCur + s * L) (a * L) offEqL offRM)
        (Results.PerfectCompletenessQPCP.cswapRaw offRM (offPf + a) (offBell + (q + s)))

lemma mwRouteProofCompP (q : ℕ) :
    PolyCompP strongCtxEnc Results.PerfectCompletenessQPCP.rawEnc (mwRouteProofRaw q) := by
  let e0 := strongCtxEnc
  let e1 := Results.PerfectCompletenessQPCP.pairEnc e0 Results.PerfectCompletenessQPCP.natEnc
  let e2 := Results.PerfectCompletenessQPCP.pairEnc e1 Results.PerfectCompletenessQPCP.natEnc
  have hc1 := PolyCompP.fst e0 Results.PerfectCompletenessQPCP.natEnc
  have hc2 := (PolyCompP.fst e1 Results.PerfectCompletenessQPCP.natEnc).seq hc1
  have pS2 := (PolyCompP.fst e1 Results.PerfectCompletenessQPCP.natEnc).seq
    (PolyCompP.snd e0 Results.PerfectCompletenessQPCP.natEnc)
  have pA2 := PolyCompP.snd e1 Results.PerfectCompletenessQPCP.natEnc
  have hL2 := scL hc2
  have hRM2 := scOffScrRouteMatch q hc2
  have hEq := PolyCompP.eqBitBlock hL2
    (PolyCompP.add (scOffScrCurPath q hc2) (PolyCompP.mul pS2 hL2))
    (PolyCompP.mul pA2 hL2)
    (scOffScrEqL q hc2)
    hRM2
  have hSwp := PolyCompP.cswap hRM2
    (PolyCompP.add (scStrongSelTotalWires q hc2) pA2)
    (PolyCompP.add (scOffMwActBell q hc2)
      (PolyCompP.add (PolyCompP.const e2 Results.PerfectCompletenessQPCP.natEnc q) pS2))
  exact PolyCompP.flatMapRange (PolyCompP.const e0 Results.PerfectCompletenessQPCP.natEnc q)
    (PolyCompP.flatMapRange (scQueryCount q hc1) (PolyCompP.conjRevRaw hEq hSwp))

def mwRoutingFullRaw (q : ℕ) (c : StrongCtx) : List Results.PerfectCompletenessQPCP.CircuitSym :=
  Results.PerfectCompletenessQPCP.conjRevRawFn (compCurPathRaw q c)
    (mwPathHitRaw q c ++ mwFirstHitRaw q c ++ mwSelectTrialRefRaw q c ++ mwRouteProofRaw q c)

lemma mwRoutingFullCompP (q : ℕ) :
    PolyCompP strongCtxEnc Results.PerfectCompletenessQPCP.rawEnc (mwRoutingFullRaw q) :=
  PolyCompP.conjRevRaw (compCurPathCompP q)
    (PolyCompP.appendRaw
      (PolyCompP.appendRaw
        (PolyCompP.appendRaw (mwPathHitCompP q) (mwFirstHitCompP q))
        (mwSelectTrialRefCompP q))
      (mwRouteProofCompP q))

def mwBellRotRaw (q : ℕ) (c : StrongCtx) : List Results.PerfectCompletenessQPCP.CircuitSym :=
  let M := sctxM c; let w := sctxW c; let L := sctxL c
  let r₀ := sctxR0 c; let R := sctxR c; let T := sctxT c
  let offBell := baseSelOff M q w L R + r₀ +
    T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1
  (List.range q).flatMap fun s =>
    Results.PerfectCompletenessQPCP.rawGate2 .opCNOT (offBell + s) (offBell + (q + s)) ++
      Results.PerfectCompletenessQPCP.rawGate1 .opH (offBell + s)

lemma mwBellRotCompP (q : ℕ) :
    PolyCompP strongCtxEnc Results.PerfectCompletenessQPCP.rawEnc (mwBellRotRaw q) := by
  let e0 := strongCtxEnc
  let e1 := Results.PerfectCompletenessQPCP.pairEnc e0 Results.PerfectCompletenessQPCP.natEnc
  have hc1 := PolyCompP.fst e0 Results.PerfectCompletenessQPCP.natEnc
  have pS1 := PolyCompP.snd e0 Results.PerfectCompletenessQPCP.natEnc
  have hRef := PolyCompP.add (scOffMwActBell q hc1) pS1
  have hPf := PolyCompP.add (scOffMwActBell q hc1)
    (PolyCompP.add (PolyCompP.const e1 Results.PerfectCompletenessQPCP.natEnc q) pS1)
  exact PolyCompP.flatMapRange (PolyCompP.const e0 Results.PerfectCompletenessQPCP.natEnc q)
    (PolyCompP.appendRaw (PolyCompP.gate2 .opCNOT hRef hPf) (PolyCompP.gate1 .opH hRef))

def mwStepRaw (q : ℕ) (c : StrongCtx) : List Results.PerfectCompletenessQPCP.CircuitSym :=
  let M := sctxM c; let w := sctxW c; let L := sctxL c
  let r₀ := sctxR0 c; let R := sctxR c; let T := sctxT c
  let oneW := Results.PerfectCompletenessQPCP.offCtrlConsts M q L R
  let scrW := oneW + 1
  let offIdx := baseSelOff M q w L R
  let offTr := offIdx + r₀
  let dum := Results.PerfectCompletenessQPCP.dummyTrialWidth q w L
  Results.PerfectCompletenessQPCP.rawGate1 .opX oneW ++
    ((List.range r₀).flatMap fun b => Results.PerfectCompletenessQPCP.rawGate1 .opH (offIdx + b)) ++
    ((List.range T).flatMap fun t =>
      fullDummyTrialRaw q w L oneW scrW (offTr + t * dum) (sctxStages c)) ++
    Results.PerfectCompletenessQPCP.rawGate1 .opX oneW ++
    mwRoutingFullRaw q c ++
    mwBellRotRaw q c

lemma mwStepCompP (q : ℕ) :
    PolyCompP strongCtxEnc Results.PerfectCompletenessQPCP.rawEnc (mwStepRaw q) := by
  let e0 := strongCtxEnc
  have hc0 := PolyCompP.idComp e0
  have hc1 := PolyCompP.fst e0 Results.PerfectCompletenessQPCP.natEnc
  have pI1 := PolyCompP.snd e0 Results.PerfectCompletenessQPCP.natEnc
  have hOne0 := scOffCtrlConsts q hc0
  have hIdxHad := PolyCompP.flatMapRange (scR0 hc0)
    (PolyCompP.gate1 .opH (PolyCompP.add (scOffMwIdx q hc1) pI1))
  have hTrials := PolyCompP.flatMapRange (scT hc0)
    (fullDummyTrialCompP q (scW hc1) (scL hc1)
      (scOffCtrlConsts q hc1) (scScrWire q hc1)
      (PolyCompP.add (scOffMwTrials q hc1) (PolyCompP.mul pI1 (scDummyWidth q hc1)))
      (scStages hc1))
  exact PolyCompP.appendRaw
    (PolyCompP.appendRaw
      (PolyCompP.appendRaw
        (PolyCompP.appendRaw
          (PolyCompP.appendRaw (PolyCompP.gate1 .opX hOne0) hIdxHad)
          hTrials)
        (PolyCompP.gate1 .opX hOne0))
      (mwRoutingFullCompP q))
    (mwBellRotCompP q)

def mwMeasGoodCopyRaw (q : ℕ) (c : StrongCtx) (step : ℕ) :
    List Results.PerfectCompletenessQPCP.CircuitSym :=
  let M := sctxM c; let w := sctxW c; let L := sctxL c
  let r₀ := sctxR0 c; let R := sctxR c; let T := sctxT c
  let offIdx := baseSelOff M q w L R
  let offGood := offIdx + r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T
  let offBell := offGood + 1
  let offScrG := offIdx + mwWorkWidth q w L r₀ T + (r₀ + 1) + q * L +
    (2 * (q * L) + 1) + (T + 1) + (2 * L + 1) + 1
  let offMeas := offIdx + mwWorkWidth q w L r₀ T + mwCleanScrWidth q w L r₀ T
  Results.PerfectCompletenessQPCP.conjRevRawFn
    (Results.PerfectCompletenessQPCP.prefixMatchConstRaw (2 * q) (fun k => offBell + k) false offScrG)
    (Results.PerfectCompletenessQPCP.rawGate3 .opToffoli (offScrG + 2 * q) offGood (offMeas + step))

def mwMeasZeroCopyRaw (q : ℕ) (c : StrongCtx) (step : ℕ) :
    List Results.PerfectCompletenessQPCP.CircuitSym :=
  let M := sctxM c; let w := sctxW c; let L := sctxL c
  let r₀ := sctxR0 c; let R := sctxR c; let T := sctxT c
  let offW := baseSelOff M q w L R
  let W_work := mwWorkWidth q w L r₀ T
  let offScrZ := offW + W_work + (r₀ + 1) + q * L +
    (2 * (q * L) + 1) + (T + 1) + (2 * L + 1) + 1 + (2 * q + 1)
  let offMeas := offW + W_work + mwCleanScrWidth q w L r₀ T
  Results.PerfectCompletenessQPCP.conjRevRawFn
    (Results.PerfectCompletenessQPCP.prefixMatchConstRaw W_work (fun i => offW + i) false offScrZ)
    (Results.PerfectCompletenessQPCP.rawGate2 .opCNOT (offScrZ + W_work) (offMeas + step))

def mwDeferredStepRaw (q : ℕ) (c : StrongCtx) (step : ℕ) :
    List Results.PerfectCompletenessQPCP.CircuitSym :=
  if !(decide (step % 2 = 1)) then
    Results.PerfectCompletenessQPCP.conjRevRawFn (mwStepRaw q c) (mwMeasGoodCopyRaw q c step)
  else
    mwMeasZeroCopyRaw q c step

lemma mwDeferredStepCompP (q : ℕ) :
    PolyCompP (Results.PerfectCompletenessQPCP.pairEnc strongCtxEnc Results.PerfectCompletenessQPCP.natEnc)
      Results.PerfectCompletenessQPCP.rawEnc (fun p => mwDeferredStepRaw q p.1 p.2) := by
  let e1 := Results.PerfectCompletenessQPCP.pairEnc strongCtxEnc Results.PerfectCompletenessQPCP.natEnc
  have hc1 := PolyCompP.fst strongCtxEnc Results.PerfectCompletenessQPCP.natEnc
  have pStep1 := PolyCompP.snd strongCtxEnc Results.PerfectCompletenessQPCP.natEnc
  have hBell1 := scOffMwActBell q hc1
  have hPmG := PolyCompP.prefixMatchLinear false
    (PolyCompP.const e1 Results.PerfectCompletenessQPCP.natEnc (2 * q))
    hBell1 (scOffScrGood q hc1)
  have hMidG := PolyCompP.gate3 .opToffoli
    (PolyCompP.add (scOffScrGood q hc1) (PolyCompP.const e1 Results.PerfectCompletenessQPCP.natEnc (2 * q)))
    (scOffMwGoodAcc q hc1)
    (PolyCompP.add (scOffMwMeas q hc1) pStep1)
  have hGood := PolyCompP.conjRevRaw hPmG hMidG
  have hEven := PolyCompP.conjRevRaw (hc1.seq (mwStepCompP q)) hGood
  have hW1 := scMwWorkWidth q hc1
  have hWork1 := scOffMwWork q hc1
  have hPmZ := PolyCompP.prefixMatchLinear false hW1 hWork1 (scOffScrZero q hc1)
  have hMidZ := PolyCompP.gate2 .opCNOT
    (PolyCompP.add (scOffScrZero q hc1) hW1)
    (PolyCompP.add (scOffMwMeas q hc1) pStep1)
  have hZero := PolyCompP.conjRevRaw hPmZ hMidZ
  exact PolyCompP.ite
    ((pStep1.seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.natOdd)).seq
      (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.boolNot))
    hEven hZero

def mwStayComputeRaw (q : ℕ) (c : StrongCtx) : List Results.PerfectCompletenessQPCP.CircuitSym :=
  let M := sctxM c; let w := sctxW c; let L := sctxL c
  let r₀ := sctxR0 c; let R := sctxR c; let T := sctxT c; let N_half := sctxN c
  let offMeas := baseSelOff M q w L R + mwWorkWidth q w L r₀ T +
    mwCleanScrWidth q w L r₀ T
  let offStay := offMeas + 2 * N_half
  (List.range (2 * N_half)).flatMap fun step =>
    if !(decide (0 < step)) then
      Results.PerfectCompletenessQPCP.rawGate2 .opCNOT (offMeas + step) (offStay + step)
    else
      Results.PerfectCompletenessQPCP.rawGate1 .opX (offStay + step) ++
        Results.PerfectCompletenessQPCP.rawGate2 .opCNOT (offMeas + (step - 1)) (offStay + step) ++
        Results.PerfectCompletenessQPCP.rawGate2 .opCNOT (offMeas + step) (offStay + step)

lemma mwStayComputeCompP (q : ℕ) :
    PolyCompP strongCtxEnc Results.PerfectCompletenessQPCP.rawEnc (mwStayComputeRaw q) := by
  let e0 := strongCtxEnc
  have hc0 := PolyCompP.idComp e0
  have hc1 := PolyCompP.fst e0 Results.PerfectCompletenessQPCP.natEnc
  have pS1 := PolyCompP.snd e0 Results.PerfectCompletenessQPCP.natEnc
  have hm0 := PolyCompP.mul (PolyCompP.const e0 Results.PerfectCompletenessQPCP.natEnc 2) (scN hc0)
  have hMeasS := PolyCompP.add (scOffMwMeas q hc1) pS1
  have hStayS := PolyCompP.add (scOffMwStay q hc1) pS1
  have hMeasPrev := PolyCompP.add (scOffMwMeas q hc1)
    (pS1.seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.natPred))
  have hElse := PolyCompP.appendRaw
    (PolyCompP.appendRaw (PolyCompP.gate1 .opX hStayS) (PolyCompP.gate2 .opCNOT hMeasPrev hStayS))
    (PolyCompP.gate2 .opCNOT hMeasS hStayS)
  exact PolyCompP.flatMapRange hm0
    (PolyCompP.ite
      ((pS1.seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.natIsPos)).seq
        (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.boolNot))
      (PolyCompP.gate2 .opCNOT hMeasS hStayS) hElse)

def verifyGatesStrongRaw (q : ℕ) (c : StrongCtx) : List Results.PerfectCompletenessQPCP.CircuitSym :=
  let M := sctxM c; let w := sctxW c; let L := sctxL c
  let r₀ := sctxR0 c; let R := sctxR c; let T := sctxT c
  let N_half := sctxN c; let k_thresh := sctxK c
  let m := 2 * N_half
  let offMeas := baseSelOff M q w L R + mwWorkWidth q w L r₀ T +
    mwCleanScrWidth q w L r₀ T
  let offStay := offMeas + m
  let offDP := offStay + m
  let offOut := Results.PerfectCompletenessQPCP.offNAOut M q L R
  ((List.range m).flatMap (mwDeferredStepRaw q c)) ++
    mwStayComputeRaw q c ++
    Results.PerfectCompletenessQPCP.oneHotCountRaw m offStay offDP ++
    ((List.range (m + 1)).flatMap fun cnt =>
      if decide (k_thresh ≤ cnt) then
        Results.PerfectCompletenessQPCP.rawGate2 .opCNOT (offDP + (m * (m + 1) + cnt)) offOut
      else [])

lemma verifyGatesStrongCompP (q : ℕ) :
    PolyCompP strongCtxEnc Results.PerfectCompletenessQPCP.rawEnc (verifyGatesStrongRaw q) := by
  let e0 := strongCtxEnc
  let e1 := Results.PerfectCompletenessQPCP.pairEnc e0 Results.PerfectCompletenessQPCP.natEnc
  have hc0 := PolyCompP.idComp e0
  have hc1 := PolyCompP.fst e0 Results.PerfectCompletenessQPCP.natEnc
  have pCnt1 := PolyCompP.snd e0 Results.PerfectCompletenessQPCP.natEnc
  have hm0 := PolyCompP.mul (PolyCompP.const e0 Results.PerfectCompletenessQPCP.natEnc 2) (scN hc0)
  have hm0_1 := PolyCompP.add hm0 (PolyCompP.const e0 Results.PerfectCompletenessQPCP.natEnc 1)
  have hm1 := PolyCompP.mul (PolyCompP.const e1 Results.PerfectCompletenessQPCP.natEnc 2) (scN hc1)
  have hm1_1 := PolyCompP.add hm1 (PolyCompP.const e1 Results.PerfectCompletenessQPCP.natEnc 1)
  have hAllSteps := PolyCompP.flatMapRange hm0 (mwDeferredStepCompP q)
  have hPop := PolyCompP.oneHotCount hm0 (scOffMwStay q hc0) (scOffMwDP q hc0)
  have hThresh := PolyCompP.flatMapRange hm0_1
    (PolyCompP.ite ((PolyCompP.pair (scK hc1) pCnt1).seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.natLe))
      (PolyCompP.gate2 .opCNOT
        (PolyCompP.add (scOffMwDP q hc1) (PolyCompP.add (PolyCompP.mul hm1 hm1_1) pCnt1))
        (scOffNAOut q hc1))
      (PolyCompP.const e1 Results.PerfectCompletenessQPCP.rawEnc []))
  exact PolyCompP.appendRaw
    (PolyCompP.appendRaw
      (PolyCompP.appendRaw hAllSteps (mwStayComputeCompP q))
      hPop)
    hThresh

/-! ### Specification Proofs for `verifyGatesStrongRaw` -/

private lemma noCtrl_compCurPathCircuit (M q w L r₀ T N_half : ℕ) :
    ∀ g ∈ compCurPathCircuit M q w L r₀ T N_half,
      Results.PerfectCompletenessQPCP.hasNoCtrlStage g = true := by
  unfold compCurPathCircuit
  refine Results.PerfectCompletenessQPCP.noCtrl_flatMap _ _ fun r _ => ?_
  refine Results.PerfectCompletenessQPCP.noCtrl_append
    (Results.PerfectCompletenessQPCP.noCtrl_append ?_ ?_)
    (Results.PerfectCompletenessQPCP.noCtrl_reverse ?_)
  · refine Results.PerfectCompletenessQPCP.noCtrl_append
      (Results.PerfectCompletenessQPCP.noCtrl_flatMap _ _ fun b _ g hg => ?_)
      (Results.PerfectCompletenessQPCP.noCtrl_of_isClassical
        (Results.PerfectCompletenessQPCP.isClassicalCircuit_prefixMatchCircuit _ _ _ _))
    split_ifs at hg <;> simp at hg
    subst hg; rfl
  · refine Results.PerfectCompletenessQPCP.noCtrl_flatMap _ _ fun s _ g hg => ?_
    rcases List.mem_map.mp hg with ⟨bit, _, rfl⟩
    rfl
  · refine Results.PerfectCompletenessQPCP.noCtrl_append
      (Results.PerfectCompletenessQPCP.noCtrl_flatMap _ _ fun b _ g hg => ?_)
      (Results.PerfectCompletenessQPCP.noCtrl_of_isClassical
        (Results.PerfectCompletenessQPCP.isClassicalCircuit_prefixMatchCircuit _ _ _ _))
    split_ifs at hg <;> simp at hg
    subst hg; rfl

private lemma encExpand_compCurPathCircuit {q r₀ T N_half : ℕ}
    (D : Results.PerfectCompletenessQPCP.GateAdaptiveVerifier q) (k_thresh : ℕ) :
    Results.PerfectCompletenessQPCP.encExpand D (strongVerCtrlScratchWire D.M q D.w D.L r₀ T N_half)
      (compCurPathCircuit D.M q D.w D.L r₀ T N_half) =
      compCurPathRaw q (mkStrongCtx r₀ T N_half k_thresh D) := by
  let scr := strongVerCtrlScratchWire D.M q D.w D.L r₀ T N_half
  unfold compCurPathCircuit compCurPathRaw baseSelOff
  dsimp only [mkStrongCtx, sctxM, sctxW, sctxL, sctxR0, sctxR, sctxT]
  refine Results.PerfectCompletenessQPCP.encExpand_finRange_flatMap D scr _ _ fun r => ?_
  rw [Results.PerfectCompletenessQPCP.encExpand_conj_rev D scr _ _
    (Results.PerfectCompletenessQPCP.noCtrl_append
      (Results.PerfectCompletenessQPCP.noCtrl_flatMap _ _ fun b _ g hg => by
        split_ifs at hg <;> simp at hg; subst hg; rfl)
      (Results.PerfectCompletenessQPCP.noCtrl_of_isClassical
        (Results.PerfectCompletenessQPCP.isClassicalCircuit_prefixMatchCircuit _ _ _ _)))]
  congr 1
  · rw [Results.PerfectCompletenessQPCP.encExpand_append]
    congr 1
    · refine Results.PerfectCompletenessQPCP.encExpand_finRange_flatMap D scr _ _ fun b => ?_
      by_cases htb : r.val.testBit b.val
      · simp [htb, Results.PerfectCompletenessQPCP.encExpand_pauliX, mwIdxWire,
          Results.PerfectCompletenessQPCP.mkBlockWire_val, offMwIdx, offMwWork, baseSelWires]
      · simp [htb]
    · exact Results.PerfectCompletenessQPCP.encExpand_prefixMatchCircuit_const D scr _ false _ _
        (fun b => Results.PerfectCompletenessQPCP.selTotalWires D.M q D.w D.L (2 ^ r₀) 0 + b)
        (Results.PerfectCompletenessQPCP.selTotalWires D.M q D.w D.L (2 ^ r₀) 0 +
          mwWorkWidth q D.w D.L r₀ T)
        (fun _ => rfl) (fun _ => rfl)
  · refine Results.PerfectCompletenessQPCP.encExpand_finRange_flatMap D scr _ _ fun s => ?_
    refine Results.PerfectCompletenessQPCP.encExpand_finRange_map D scr _ _ fun bit => ?_
    rw [Results.PerfectCompletenessQPCP.encExpand_toffoli]
    simp [scrPrefR0Wire, strongVerPathWire, embBaseToStrongVer,
      Results.PerfectCompletenessQPCP.selPathWire, Results.PerfectCompletenessQPCP.selDummyBlockWire,
      scrCurPathWire, scrCurPathFlatWire, Results.PerfectCompletenessQPCP.mkBlockWire_val,
      offScrCurPath, offScrPrefR0, offCleanScr, offMwWork, baseSelWires, Nat.add_assoc]

private lemma encExpand_mwRoutingFullCircuit {q r₀ T N_half : ℕ}
    (D : Results.PerfectCompletenessQPCP.GateAdaptiveVerifier q) (k_thresh : ℕ) :
    Results.PerfectCompletenessQPCP.encExpand D (strongVerCtrlScratchWire D.M q D.w D.L r₀ T N_half)
      (mwRoutingFullCircuit D.M q D.w D.L r₀ T N_half) =
      mwRoutingFullRaw q (mkStrongCtx r₀ T N_half k_thresh D) := by
  let scr := strongVerCtrlScratchWire D.M q D.w D.L r₀ T N_half
  unfold mwRoutingFullCircuit mwRoutingFullRaw
  rw [Results.PerfectCompletenessQPCP.encExpand_conj_rev D scr _ _
      (noCtrl_compCurPathCircuit D.M q D.w D.L r₀ T N_half),
    encExpand_compCurPathCircuit D k_thresh]
  congr 1
  rw [Results.PerfectCompletenessQPCP.encExpand_append, Results.PerfectCompletenessQPCP.encExpand_append,
    Results.PerfectCompletenessQPCP.encExpand_append]
  congr 1
  · congr 1
    · congr 1
      · unfold mwPathHitCircuit mwPathHitRaw baseSelOff
        dsimp only [mkStrongCtx, sctxM, sctxW, sctxL, sctxR0, sctxR, sctxT]
        refine Results.PerfectCompletenessQPCP.encExpand_finRange_flatMap D scr _ _ fun t => ?_
        exact Results.PerfectCompletenessQPCP.encExpand_eqBitBlockCircuit D scr _ _ _ _ _ _ _ _ _ _ _ _
          (fun k => by simp [mwTrialPathFlatWire, mwTrialWire,
            Results.PerfectCompletenessQPCP.mkBlockWire_val, Nat.add_assoc])
          (fun _ => rfl) (fun _ => rfl)
      · unfold mwFirstHitCircuit mwFirstHitRaw baseSelOff
        dsimp only [mkStrongCtx, sctxM, sctxW, sctxL, sctxR0, sctxR, sctxT]
        refine Results.PerfectCompletenessQPCP.encExpand_finRange_flatMap D scr _ _ fun t => ?_
        rw [Results.PerfectCompletenessQPCP.encExpand_conj_rev D scr _ _
          (Results.PerfectCompletenessQPCP.noCtrl_of_isClassical
            (Results.PerfectCompletenessQPCP.isClassicalCircuit_prefixMatchCircuit _ _ _ _))]
        congr 1
        · exact Results.PerfectCompletenessQPCP.encExpand_prefixMatchCircuit_const D scr _ false _ _
            (fun i => offMwPathHit D.M q D.w D.L r₀ T + i)
            (offScrPrefT D.M q D.w D.L r₀ T)
            (fun _ => rfl) (fun _ => rfl)
        · rw [Results.PerfectCompletenessQPCP.encExpand_toffoli]
          rfl
    · unfold mwSelectTrialRefCircuit mwSelectTrialRefRaw baseSelOff
      dsimp only [mkStrongCtx, sctxM, sctxW, sctxL, sctxR0, sctxR, sctxT]
      refine Results.PerfectCompletenessQPCP.encExpand_finRange_flatMap D scr _ _ fun t => ?_
      rw [Results.PerfectCompletenessQPCP.encExpand_append, Results.PerfectCompletenessQPCP.encExpand_toffoli]
      congr 1
      refine Results.PerfectCompletenessQPCP.encExpand_finRange_flatMap D scr _ _ fun s => ?_
      rw [Results.PerfectCompletenessQPCP.encExpand_cswapCircuit]
      rfl
  · unfold mwRouteProofCircuit mwRouteProofRaw baseSelOff
    dsimp only [mkStrongCtx, sctxM, sctxW, sctxL, sctxR0, sctxR, sctxT, sctxN]
    refine Results.PerfectCompletenessQPCP.encExpand_finRange_flatMap D scr _ _ fun s => ?_
    refine Results.PerfectCompletenessQPCP.encExpand_finRange_flatMap D scr _ _ fun a => ?_
    rw [Results.PerfectCompletenessQPCP.encExpand_conj_rev D scr _ _
      (Results.PerfectCompletenessQPCP.noCtrl_of_isClassical
        (Results.PerfectCompletenessQPCP.isClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _))]
    congr 1
    · exact Results.PerfectCompletenessQPCP.encExpand_eqBitBlockCircuit D scr _ _ _ _ _ _ _ _ _ _ _ _
        (fun bit => by simp [scrCurPathWire, scrCurPathFlatWire,
          Results.PerfectCompletenessQPCP.mkBlockWire_val, Nat.add_assoc])
        (fun bit => by simp [strongVerNAQueryWire, embBaseToStrongVer,
          Results.PerfectCompletenessQPCP.selNAQueryWire, Results.PerfectCompletenessQPCP.mkBlockWire_val])
        (fun _ => rfl)
    · rw [Results.PerfectCompletenessQPCP.encExpand_cswapCircuit]
      rfl

private lemma encExpand_mwStepTemplate {q r₀ T N_half : ℕ}
    (D : Results.PerfectCompletenessQPCP.GateAdaptiveVerifier q) (k_thresh : ℕ) :
    Results.PerfectCompletenessQPCP.encExpand D (strongVerCtrlScratchWire D.M q D.w D.L r₀ T N_half)
      (mwStepTemplate D.M q D.w D.L r₀ T N_half) =
      mwStepRaw q (mkStrongCtx r₀ T N_half k_thresh D) := by
  let scr := strongVerCtrlScratchWire D.M q D.w D.L r₀ T N_half
  unfold mwStepTemplate mwStepRaw baseSelOff
  dsimp only [mkStrongCtx, sctxM, sctxW, sctxL, sctxR0, sctxR, sctxT, sctxStages]
  rw [Results.PerfectCompletenessQPCP.encExpand_append, Results.PerfectCompletenessQPCP.encExpand_append,
    Results.PerfectCompletenessQPCP.encExpand_append, Results.PerfectCompletenessQPCP.encExpand_append,
    Results.PerfectCompletenessQPCP.encExpand_append, Results.PerfectCompletenessQPCP.encExpand_pauliX,
    encExpand_mwRoutingFullCircuit D k_thresh]
  have hone_val : (strongVerOneWire D.M q D.w D.L r₀ T N_half).val =
      Results.PerfectCompletenessQPCP.offCtrlConsts D.M q D.L (2 ^ r₀) := by
    simp [strongVerOneWire, embBaseToStrongVer, Results.PerfectCompletenessQPCP.selOneWire,
      Results.PerfectCompletenessQPCP.mkBlockWire_val]
  have hscr_val : scr.val = Results.PerfectCompletenessQPCP.offCtrlConsts D.M q D.L (2 ^ r₀) + 1 := by
    simp [scr, strongVerCtrlScratchWire, embBaseToStrongVer,
      Results.PerfectCompletenessQPCP.selCtrlScratchWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
  have hHad : Results.PerfectCompletenessQPCP.encExpand D scr
      ((List.finRange r₀).map fun b => .hadamard (mwIdxWire D.M q D.w D.L r₀ T N_half b)) =
      ((List.range r₀).flatMap fun b =>
        Results.PerfectCompletenessQPCP.rawGate1 .opH
          (Results.PerfectCompletenessQPCP.selTotalWires D.M q D.w D.L (2 ^ r₀) 0 + b)) := by
    refine Results.PerfectCompletenessQPCP.encExpand_finRange_map D scr _ _ fun b => ?_
    rw [Results.PerfectCompletenessQPCP.encExpand_hadamard]; rfl
  have hTr : Results.PerfectCompletenessQPCP.encExpand D scr
      ((List.finRange T).flatMap fun t =>
        fullDummyTrialCircuit
          (strongVerOneWire D.M q D.w D.L r₀ T N_half)
          (mwTrialEmb D.M q D.w D.L r₀ T N_half t)
          (by intro u; exact fin_ne_of_val_ne (by
            have hone : (strongVerOneWire D.M q D.w D.L r₀ T N_half).val <
                baseSelWires D.M q D.w D.L r₀ :=
              (Results.PerfectCompletenessQPCP.selOneWire D.M q D.w D.L (2 ^ r₀) 0).isLt
            simp only [mwTrialEmb_apply, mwTrialWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
            unfold offMwTrials offMwIdx offMwWork; omega))) =
      ((List.range T).flatMap fun t =>
        fullDummyTrialRaw q D.w D.L
          (Results.PerfectCompletenessQPCP.offCtrlConsts D.M q D.L (2 ^ r₀))
          (Results.PerfectCompletenessQPCP.offCtrlConsts D.M q D.L (2 ^ r₀) + 1)
          (Results.PerfectCompletenessQPCP.selTotalWires D.M q D.w D.L (2 ^ r₀) 0 + r₀ +
            t * Results.PerfectCompletenessQPCP.dummyTrialWidth q D.w D.L)
          (Results.PerfectCompletenessQPCP.stagesBlob D)) := by
    refine Results.PerfectCompletenessQPCP.encExpand_finRange_flatMap D scr _ _ fun t => ?_
    rw [encExpand_fullDummyTrialCircuit D
      (strongVerOneWire D.M q D.w D.L r₀ T N_half) scr
      (mwTrialEmb D.M q D.w D.L r₀ T N_half t) _
      (fin_ne_of_val_ne (by rw [hone_val, hscr_val]; omega))
      (fun u => fin_ne_of_val_ne (by
        have hbase : scr.val < baseSelWires D.M q D.w D.L r₀ :=
          (Results.PerfectCompletenessQPCP.selCtrlScratchWire D.M q D.w D.L (2 ^ r₀) 0).isLt
        simp only [mwTrialEmb_apply, mwTrialWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offMwTrials offMwIdx offMwWork; omega))
      (offMwTrials D.M q D.w D.L r₀ + t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q D.w D.L)
      (fun u => by simp [mwTrialEmb_apply, mwTrialWire, Results.PerfectCompletenessQPCP.mkBlockWire_val,
        Nat.add_assoc]),
      hone_val, hscr_val]
  have hBell : Results.PerfectCompletenessQPCP.encExpand D scr
      (mwBellRotCircuit D.M q D.w D.L r₀ T N_half) =
      mwBellRotRaw q (mkStrongCtx r₀ T N_half k_thresh D) := by
    unfold mwBellRotCircuit mwBellRotRaw baseSelOff
    dsimp only [mkStrongCtx, sctxM, sctxW, sctxL, sctxR0, sctxR, sctxT]
    refine Results.PerfectCompletenessQPCP.encExpand_finRange_flatMap D scr _ _ fun s => ?_
    rw [show ([.cnot _ _ _, .hadamard _] : Results.PerfectCompletenessQPCP.TemplateCircuit q D.L D.w _) =
      [.cnot _ _ _] ++ [.hadamard _] from rfl,
      Results.PerfectCompletenessQPCP.encExpand_append, Results.PerfectCompletenessQPCP.encExpand_cnot,
      Results.PerfectCompletenessQPCP.encExpand_hadamard]
    simp [mwActRefWire, mwActPfWire, mwActBellWire, Results.PerfectCompletenessQPCP.mkBlockWire_val,
      offMwActBell, offMwGoodAcc, offMwFirstHit, offMwPathHit, offMwTrials, offMwIdx,
      offMwWork, baseSelWires]
  rw [hone_val, hHad, hTr, hBell]
  rfl

theorem verifyGatesStrongRaw_spec {q r₀ T N_half k_thresh : ℕ}
    (D : Results.PerfectCompletenessQPCP.GateAdaptiveVerifier q) :
    verifyGatesStrongRaw q (mkStrongCtx r₀ T N_half k_thresh D) =
      ((compilePCGateStrong r₀ T N_half k_thresh D).verifyGates).flatMap
        Results.PerfectCompletenessQPCP.encodeUnivGate := by
  let scr := strongVerCtrlScratchWire D.M q D.w D.L r₀ T N_half
  symm
  change Results.PerfectCompletenessQPCP.encExpand D scr
      (verifyTemplateStrong D.M q D.w D.L r₀ T N_half k_thresh) = _
  unfold verifyTemplateStrong verifyGatesStrongRaw baseSelOff
  dsimp only [mkStrongCtx, sctxM, sctxW, sctxL, sctxR0, sctxR, sctxT, sctxN, sctxK]
  rw [Results.PerfectCompletenessQPCP.encExpand_append, Results.PerfectCompletenessQPCP.encExpand_append,
    Results.PerfectCompletenessQPCP.encExpand_append]
  congr 1
  · congr 1
    · congr 1
      · refine Results.PerfectCompletenessQPCP.encExpand_finRange_flatMap D scr _ _ fun step => ?_
        unfold mwDeferredStepCircuit mwDeferredStepRaw
        have hpar : (step.val % 2 = 0) ↔ ((!(decide (step.val % 2 = 1))) = true) := by
          constructor
          · intro h0
            have h1 : ¬ (step.val % 2 = 1) := by omega
            rw [decide_eq_false h1]; rfl
          · intro h1; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1; omega
        by_cases hev : step.val % 2 = 0
        · rw [ite_eq_left_iff.mpr fun h => False.elim (h hev),
              ite_eq_left_iff.mpr fun h => False.elim (h (hpar.mp hev)),
              Results.PerfectCompletenessQPCP.encExpand_conj_inv, encExpand_mwStepTemplate D k_thresh]
          congr 1
          unfold mwMeasGoodCopyCircuit mwMeasGoodCopyRaw baseSelOff
          dsimp only [mkStrongCtx, sctxM, sctxW, sctxL, sctxR0, sctxR, sctxT]
          rw [Results.PerfectCompletenessQPCP.encExpand_conj_rev D scr _ _
            (Results.PerfectCompletenessQPCP.noCtrl_of_isClassical
              (Results.PerfectCompletenessQPCP.isClassicalCircuit_prefixMatchCircuit _ _ _ _))]
          congr 1
          · exact Results.PerfectCompletenessQPCP.encExpand_prefixMatchCircuit_const D scr _ false _ _
              (fun k => offMwActBell D.M q D.w D.L r₀ T + k)
              (offScrGood D.M q D.w D.L r₀ T)
              (fun _ => rfl) (fun _ => rfl)
          · rw [Results.PerfectCompletenessQPCP.encExpand_toffoli]
            rfl
        · have hodd : ¬ ((!(decide (step.val % 2 = 1))) = true) :=
            fun h => hev (hpar.mpr h)
          rw [ite_eq_right_iff.mpr fun h => False.elim (hev h),
              ite_eq_right_iff.mpr fun h => False.elim (hodd h)]
          unfold mwMeasZeroCopyCircuit mwMeasZeroCopyRaw baseSelOff
          dsimp only [mkStrongCtx, sctxM, sctxW, sctxL, sctxR0, sctxR, sctxT]
          rw [Results.PerfectCompletenessQPCP.encExpand_conj_rev D scr _ _
            (Results.PerfectCompletenessQPCP.noCtrl_of_isClassical
              (Results.PerfectCompletenessQPCP.isClassicalCircuit_prefixMatchCircuit _ _ _ _))]
          congr 1
          · exact Results.PerfectCompletenessQPCP.encExpand_prefixMatchCircuit_const D scr _ false _ _
              (fun i => offMwWork D.M q D.w D.L r₀ + i)
              (offScrZero D.M q D.w D.L r₀ T)
              (fun _ => rfl) (fun _ => rfl)
          · rw [Results.PerfectCompletenessQPCP.encExpand_cnot]
            rfl
      · unfold mwStayComputeCircuit mwStayComputeRaw baseSelOff
        dsimp only [mkStrongCtx, sctxM, sctxW, sctxL, sctxR0, sctxR, sctxT, sctxN]
        refine Results.PerfectCompletenessQPCP.encExpand_finRange_flatMap D scr _ _ fun step => ?_
        by_cases hs0 : step.val = 0
        · rw [dite_eq_left_of_eq_true (eq_true hs0)]
          have hnp : (!(decide (0 < step.val))) = true := by simp [hs0]
          rw [ite_eq_left_iff.mpr fun h => False.elim (h hnp),
            Results.PerfectCompletenessQPCP.encExpand_cnot]
          rfl
        · rw [dite_eq_right_iff.mpr fun h => False.elim (hs0 h)]
          have hp : ¬ ((!(decide (0 < step.val))) = true) := by
            have hpos : 0 < step.val := Nat.pos_of_ne_zero hs0
            simp [hpos]
          rw [ite_eq_right_iff.mpr fun h => False.elim (hp h)]
          rw [show ([.pauliX _, .cnot _ _ _, .cnot _ _ _] :
              Results.PerfectCompletenessQPCP.TemplateCircuit q D.L D.w _) =
            [.pauliX _] ++ [.cnot _ _ _] ++ [.cnot _ _ _] from rfl,
            Results.PerfectCompletenessQPCP.encExpand_append, Results.PerfectCompletenessQPCP.encExpand_append,
            Results.PerfectCompletenessQPCP.encExpand_pauliX,
            Results.PerfectCompletenessQPCP.encExpand_cnot, Results.PerfectCompletenessQPCP.encExpand_cnot]
          rfl
    · exact Results.PerfectCompletenessQPCP.encExpand_oneHotCountCircuit D scr _ _ _ _ _
        (fun _ => rfl) (fun _ => rfl)
  · refine Results.PerfectCompletenessQPCP.encExpand_finRange_flatMap D scr _ _ fun cnt => ?_
    by_cases hkc : k_thresh ≤ cnt.val
    · rw [ite_eq_left_iff.mpr fun h => False.elim (h hkc),
          ite_eq_left_iff.mpr fun h => False.elim (h (decide_eq_true hkc)),
          Results.PerfectCompletenessQPCP.encExpand_cnot]
      simp [mwDPWire, strongVerNAOutWire, embBaseToStrongVer,
        Results.PerfectCompletenessQPCP.selNAOutWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
    · have hn : ¬ (decide (k_thresh ≤ cnt.val) = true) :=
        fun h => hkc (of_decide_eq_true h)
      rw [ite_eq_right_iff.mpr fun h => False.elim (hkc h),
          ite_eq_right_iff.mpr fun h => False.elim (hn h),
          Results.PerfectCompletenessQPCP.encExpand_nil]

/-! ## 5. End-to-End `FinStackTM2ComputableInPolyTime` Compiler and Polynomial Bounds -/

def compilePCGateStrongCtxRaw (q : ℕ) (c : StrongCtx) :
    List Results.PerfectCompletenessQPCP.CircuitSym :=
  let M := sctxM c; let w := sctxW c; let L := sctxL c
  let r₀ := sctxR0 c; let R := sctxR c; let T := sctxT c; let N_half := sctxN c
  let q' := Results.PerfectCompletenessQPCP.compiledQueryCount M q R
  let w' := Results.PerfectCompletenessQPCP.compiledWorkspaceWidth M q w L R 0 +
    extraStrongWidth q w L r₀ T N_half
  Results.PerfectCompletenessQPCP.encodeNatField M ++
    Results.PerfectCompletenessQPCP.encodeNatField q' ++
    Results.PerfectCompletenessQPCP.encodeNatField w' ++
    Results.PerfectCompletenessQPCP.encodeNatField L ++
    Results.PerfectCompletenessQPCP.selectGatesRaw q R (sctxToCompCtx c) ++ [.stageSep] ++
    verifyGatesStrongRaw q c ++ [.stageSep]

lemma compilePCGateStrongCtxCompP (q : ℕ) :
    PolyCompP strongCtxEnc Results.PerfectCompletenessQPCP.rawEnc (compilePCGateStrongCtxRaw q) := by
  have hc0 := PolyCompP.idComp strongCtxEnc
  have hHdr := PolyCompP.appendRaw
    (PolyCompP.appendRaw
      (PolyCompP.appendRaw
        ((scM hc0).seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.encodeNatFieldComp))
        ((scQueryCount q hc0).seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.encodeNatFieldComp)))
      ((scStrongWorkspaceWidth q hc0).seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.encodeNatFieldComp)))
    ((scL hc0).seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.encodeNatFieldComp))
  have hSep := PolyCompP.const strongCtxEnc Results.PerfectCompletenessQPCP.rawEnc [.stageSep]
  exact PolyCompP.appendRaw
    (PolyCompP.appendRaw
      (PolyCompP.appendRaw
        (PolyCompP.appendRaw hHdr (selectGatesStrongCompP q))
        hSep)
      (verifyGatesStrongCompP q))
    hSep

theorem compilePCGateStrongCtxRaw_spec {q r₀ T N_half k_thresh : ℕ}
    (D : Results.PerfectCompletenessQPCP.GateAdaptiveVerifier q) :
    compilePCGateStrongCtxRaw q (mkStrongCtx r₀ T N_half k_thresh D) =
      Results.PerfectCompletenessQPCP.encodeGateNonAdaptive
        (compilePCGateStrong r₀ T N_half k_thresh D) := by
  unfold compilePCGateStrongCtxRaw Results.PerfectCompletenessQPCP.encodeGateNonAdaptive
  dsimp only []
  rw [show sctxR (mkStrongCtx r₀ T N_half k_thresh D) = 2 ^ r₀ from rfl,
    selectGatesStrongRaw_spec D, verifyGatesStrongRaw_spec D]
  rfl

/-- Compiled strong-error-reduction non-adaptive verifier for instance `x : List Bool` under
schedule polynomials `(p_s_num, p_c_num, p_den, p_c_err, p_s_exp)`. -/
def compileStrongInstance {q : ℕ}
    (p_s_num p_c_num p_den p_c_err p_s_exp : Polynomial ℕ)
    (gen : List Bool → GateAdaptiveVerifier q) (x : List Bool) :
    GateNonAdaptiveVerifier :=
  let n := x.length
  let s_num := p_s_num.eval n
  let c_num := p_c_num.eval n
  let den := p_den.eval n
  let ec_err := p_c_err.eval n
  let es_exp := p_s_exp.eval n
  let D := gen x
  compileGateStrong
    (strongLogR q s_num c_num den ec_err es_exp)
    (strongT q D.M den ec_err)
    (strongN q den ec_err es_exp)
    (strongKThresh q s_num c_num den ec_err es_exp)
    D

/-- Deterministic polynomial-time finite-stack `TM2` synthesis of `compileStrongInstance`. -/
theorem composeStrongUniformCompilerTM_nonempty {q : ℕ}
    (p_s_num p_c_num p_den p_c_err p_s_exp : Polynomial ℕ)
    (gen : List Bool → GateAdaptiveVerifier q)
    (hGen : Nonempty (FinStackTM2ComputableInPolyTime (id : List Bool → List Bool)
      encodeGateAdaptive gen)) :
    Nonempty (FinStackTM2ComputableInPolyTime (id : List Bool → List Bool)
      encodeGateNonAdaptive
      (compileStrongInstance p_s_num p_c_num p_den p_c_err p_s_exp gen)) := by
  rcases hGen with ⟨cGen⟩
  let hGenId : FinStackTM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List CircuitSym → List CircuitSym) (fun x => encodeGateAdaptive (gen x)) :=
    finStackReencode cGen id (fun _ => rfl) (fun _ => rfl)
  let hToPC : FinStackTM2ComputableInPolyTime
      (id : List CircuitSym → List CircuitSym)
      (id : List Results.PerfectCompletenessQPCP.CircuitSym → List Results.PerfectCompletenessQPCP.CircuitSym)
      (List.map toPCCircuitSym) :=
    mapListFinStackTM2 toPCCircuitSym
  let hGenPC : FinStackTM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Results.PerfectCompletenessQPCP.CircuitSym → List Results.PerfectCompletenessQPCP.CircuitSym)
      (fun x => Results.PerfectCompletenessQPCP.encodeGateAdaptive (toPCGateAdaptive (gen x))) :=
    finStackReencode (compFinStackTM2 hGenId hToPC) id (fun _ => rfl)
      (fun x => encodeGateAdaptive_map_toPCCircuitSym (gen x))
  have hGenRaw : PolyCompP Results.PerfectCompletenessQPCP.boolListEnc Results.PerfectCompletenessQPCP.rawEnc
      (fun x => Results.PerfectCompletenessQPCP.encodeGateAdaptive (toPCGateAdaptive (gen x))) :=
    ⟨compFinStackTM2 (compFinStackTM2 Results.PerfectCompletenessQPCP.treeToBoolList hGenPC)
      Results.PerfectCompletenessQPCP.circuitSymToRaw⟩
  let eB := Results.PerfectCompletenessQPCP.boolListEnc
  have hLen := PolyCompP.ofRaw Results.PerfectCompletenessQPCP.boolListLenPrim
  have hS := hLen.seq (PolyCompP.ofRaw (Results.PerfectCompletenessQPCP.polyEvalComp p_s_num))
  have hC := hLen.seq (PolyCompP.ofRaw (Results.PerfectCompletenessQPCP.polyEvalComp p_c_num))
  have hD := hLen.seq (PolyCompP.ofRaw (Results.PerfectCompletenessQPCP.polyEvalComp p_den))
  have hEc := hLen.seq (PolyCompP.ofRaw (Results.PerfectCompletenessQPCP.polyEvalComp p_c_err))
  have hEs := hLen.seq (PolyCompP.ofRaw (Results.PerfectCompletenessQPCP.polyEvalComp p_s_exp))
  have hM := hGenRaw.seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.parseNatField)
  have hR1 := hGenRaw.seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.dropNatField)
  have hW := hR1.seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.parseNatField)
  have hR2 := hR1.seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.dropNatField)
  have hL := hR2.seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.parseNatField)
  have hStg := hR2.seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.dropNatField)
  have hGap := PolyCompP.sub hC hS
  have hIG : PolyCompP eB Results.PerfectCompletenessQPCP.natEnc
      (fun x => strongInvGap (p_s_num.eval x.length) (p_c_num.eval x.length)
        (p_den.eval x.length)) :=
    (PolyCompP.pair
      (PolyCompP.sub (PolyCompP.add hD hGap) (PolyCompP.const eB Results.PerfectCompletenessQPCP.natEnc 1))
      hGap).seq natDivP
  have hEcInv := PolyCompP.add hEc (PolyCompP.const eB Results.PerfectCompletenessQPCP.natEnc 2)
  have hEsLog := PolyCompP.add hEs (PolyCompP.const eB Results.PerfectCompletenessQPCP.natEnc 1)
  have hMom := PolyCompP.mul
    (PolyCompP.mul (PolyCompP.const eB Results.PerfectCompletenessQPCP.natEnc 4) hIG)
    (PolyCompP.add (PolyCompP.const eB Results.PerfectCompletenessQPCP.natEnc 1) hEsLog)
  have hIG2 := hIG.seq (PolyCompP.ofRaw (Results.PerfectCompletenessQPCP.natPowConst 2))
  have hRtgt : PolyCompP eB Results.PerfectCompletenessQPCP.natEnc
      (fun x => strongRTarget q (p_s_num.eval x.length) (p_c_num.eval x.length)
        (p_den.eval x.length) (p_c_err.eval x.length) (p_s_exp.eval x.length)) :=
    PolyCompP.add
      (PolyCompP.mul
        (PolyCompP.mul (PolyCompP.const eB Results.PerfectCompletenessQPCP.natEnc (128 * 2 ^ q)) hIG2)
        hEcInv)
      (PolyCompP.mul
        (PolyCompP.mul (PolyCompP.const eB Results.PerfectCompletenessQPCP.natEnc (32 * 4 ^ q)) hIG2)
        hMom)
  have hR0 := hRtgt.seq (PolyCompP.ofRaw Results.PerfectCompletenessQPCP.natClog2)
  have hR := hRtgt.seq natPow2ClogP
  have hM_pow_q := hM.seq (PolyCompP.ofRaw (Results.PerfectCompletenessQPCP.natPowConst q))
  have hD2 := hD.seq (PolyCompP.ofRaw (Results.PerfectCompletenessQPCP.natPowConst 2))
  have hT : PolyCompP eB Results.PerfectCompletenessQPCP.natEnc
      (fun x => strongT q
        (Results.PerfectCompletenessQPCP.parseNatFieldFn
          (Results.PerfectCompletenessQPCP.encodeGateAdaptive (toPCGateAdaptive (gen x))))
        (p_den.eval x.length) (p_c_err.eval x.length)) :=
    PolyCompP.mul
      (PolyCompP.mul
        (PolyCompP.mul (PolyCompP.const eB Results.PerfectCompletenessQPCP.natEnc (128 * 4 ^ q)) hM_pow_q)
        hD2)
      hEcInv
  have hM0 := PolyCompP.mul
    (PolyCompP.mul (PolyCompP.const eB Results.PerfectCompletenessQPCP.natEnc (32 * 4 ^ q)) hD)
    (PolyCompP.add
      (PolyCompP.add (PolyCompP.mul (PolyCompP.const eB Results.PerfectCompletenessQPCP.natEnc 2) hEcInv)
        (PolyCompP.const eB Results.PerfectCompletenessQPCP.natEnc 1))
      hEsLog)
  have hN := PolyCompP.mul
    (PolyCompP.mul (PolyCompP.const eB Results.PerfectCompletenessQPCP.natEnc (4 * 4 ^ q)) hD)
    hM0
  have hK := PolyCompP.mul
    (PolyCompP.add
      (PolyCompP.mul (PolyCompP.const eB Results.PerfectCompletenessQPCP.natEnc 3) hS)
      (PolyCompP.mul (PolyCompP.const eB Results.PerfectCompletenessQPCP.natEnc 5) hC))
    hM0
  have hCtx := PolyCompP.pair
    (PolyCompP.pair
      (PolyCompP.pair hM (PolyCompP.pair hW hL))
      (PolyCompP.pair (PolyCompP.pair hR0 hR) (PolyCompP.pair hT (PolyCompP.pair hN hK))))
    hStg
  rcases hCtx.seq (compilePCGateStrongCtxCompP q) with ⟨cOutRaw⟩
  let hOutPC : FinStackTM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Results.PerfectCompletenessQPCP.CircuitSym → List Results.PerfectCompletenessQPCP.CircuitSym) _ :=
    compFinStackTM2 (compFinStackTM2 Results.PerfectCompletenessQPCP.boolListToTree cOutRaw)
      Results.PerfectCompletenessQPCP.rawToCircuitSym
  let hOfPC : FinStackTM2ComputableInPolyTime
      (id : List Results.PerfectCompletenessQPCP.CircuitSym → List Results.PerfectCompletenessQPCP.CircuitSym)
      (id : List CircuitSym → List CircuitSym)
      (List.map ofPCCircuitSym) :=
    mapListFinStackTM2 ofPCCircuitSym
  refine ⟨finStackReencode (compFinStackTM2 hOutPC hOfPC) id (fun _ => rfl) (fun x => ?_)⟩
  dsimp only [Function.comp_def, id_eq]
  have hhdr := Results.PerfectCompletenessQPCP.encodeGateAdaptive_eq_header_stagesBlob
    (toPCGateAdaptive (gen x))
  have hM_eq : Results.PerfectCompletenessQPCP.parseNatFieldFn
      (Results.PerfectCompletenessQPCP.encodeGateAdaptive (toPCGateAdaptive (gen x))) = (gen x).M := by
    rw [hhdr, Results.PerfectCompletenessQPCP.parseNatFieldFn_encodeNatField]; rfl
  have hW_eq : Results.PerfectCompletenessQPCP.parseNatFieldFn
      (Results.PerfectCompletenessQPCP.dropNatFieldFn
        (Results.PerfectCompletenessQPCP.encodeGateAdaptive (toPCGateAdaptive (gen x)))) = (gen x).w := by
    rw [hhdr, Results.PerfectCompletenessQPCP.dropNatFieldFn_encodeNatField,
      Results.PerfectCompletenessQPCP.parseNatFieldFn_encodeNatField]; rfl
  have hL_eq : Results.PerfectCompletenessQPCP.parseNatFieldFn
      (Results.PerfectCompletenessQPCP.dropNatFieldFn (Results.PerfectCompletenessQPCP.dropNatFieldFn
        (Results.PerfectCompletenessQPCP.encodeGateAdaptive (toPCGateAdaptive (gen x))))) = (gen x).L := by
    rw [hhdr, Results.PerfectCompletenessQPCP.dropNatFieldFn_encodeNatField,
      Results.PerfectCompletenessQPCP.dropNatFieldFn_encodeNatField,
      Results.PerfectCompletenessQPCP.parseNatFieldFn_encodeNatField]; rfl
  have hStg_eq : Results.PerfectCompletenessQPCP.dropNatFieldFn
      (Results.PerfectCompletenessQPCP.dropNatFieldFn (Results.PerfectCompletenessQPCP.dropNatFieldFn
        (Results.PerfectCompletenessQPCP.encodeGateAdaptive (toPCGateAdaptive (gen x))))) =
      Results.PerfectCompletenessQPCP.stagesBlob (toPCGateAdaptive (gen x)) := by
    rw [hhdr, Results.PerfectCompletenessQPCP.dropNatFieldFn_encodeNatField,
      Results.PerfectCompletenessQPCP.dropNatFieldFn_encodeNatField,
      Results.PerfectCompletenessQPCP.dropNatFieldFn_encodeNatField]
  rw [hM_eq, hW_eq, hL_eq, hStg_eq]
  let n := x.length
  let r₀ := strongLogR q (p_s_num.eval n) (p_c_num.eval n) (p_den.eval n)
    (p_c_err.eval n) (p_s_exp.eval n)
  let T := strongT q (gen x).M (p_den.eval n) (p_c_err.eval n)
  let N_half := strongN q (p_den.eval n) (p_c_err.eval n) (p_s_exp.eval n)
  let k_th := strongKThresh q (p_s_num.eval n) (p_c_num.eval n) (p_den.eval n)
    (p_c_err.eval n) (p_s_exp.eval n)
  have hctx_eq :
      ((((gen x).M, ((gen x).w, (gen x).L)),
        ((r₀, 2 ^ r₀), (T, (N_half, k_th)))),
        Results.PerfectCompletenessQPCP.stagesBlob (toPCGateAdaptive (gen x))) =
      mkStrongCtx r₀ T N_half k_th (toPCGateAdaptive (gen x)) := rfl
  change List.map ofPCCircuitSym
      (compilePCGateStrongCtxRaw q
        ((((gen x).M, ((gen x).w, (gen x).L)),
          ((r₀, 2 ^ r₀), (T, (N_half, k_th)))),
          Results.PerfectCompletenessQPCP.stagesBlob (toPCGateAdaptive (gen x)))) =
    encodeGateNonAdaptive (compileStrongInstance p_s_num p_c_num p_den p_c_err p_s_exp gen x)
  rw [hctx_eq, compilePCGateStrongCtxRaw_spec, encodeGateNonAdaptive_map_ofPCCircuitSym]
  rfl

/-! ### Explicit `Polynomial ℕ` Upper Bounds `(polyStrongWorkspace, pL, polyStrongGates)` -/

private lemma nat_clog2_le_self : ∀ m : ℕ, Nat.clog 2 m ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      by_cases hm : 1 < m
      · rw [Nat.clog_of_one_lt (by decide : 1 < 2) hm]
        have hlt : (m + 2 - 1) / 2 < m := by omega
        have h1 := ih ((m + 2 - 1) / 2) hlt
        omega
      · rw [Nat.clog]; simp [hm]

private lemma two_pow_clog2_le : ∀ m : ℕ, 2 ^ Nat.clog 2 m ≤ 2 * m + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      by_cases hm : 1 < m
      · rw [Nat.clog_of_one_lt (by decide : 1 < 2) hm, pow_succ]
        have hsub : (m + 2 - 1) / 2 = (m + 1) / 2 := by omega
        rw [hsub]
        by_cases hm2 : 1 < (m + 1) / 2
        · have hle : 2 ^ Nat.clog 2 ((m + 1) / 2) ≤ 2 * ((m + 1) / 2 - 1) := by
            clear ih
            let m' := (m + 1) / 2
            change 2 ^ Nat.clog 2 m' ≤ 2 * (m' - 1)
            have hm' : 1 < m' := hm2
            suffices hgen : ∀ k : ℕ, 1 < k → 2 ^ Nat.clog 2 k ≤ 2 * (k - 1) from hgen m' hm'
            intro k
            induction k using Nat.strong_induction_on with
            | h k ihk =>
                intro hk1
                rw [Nat.clog_of_one_lt (by decide : 1 < 2) hk1, pow_succ]
                have hk_sub : (k + 2 - 1) / 2 = (k + 1) / 2 := by omega
                rw [hk_sub]
                by_cases hk2 : 1 < (k + 1) / 2
                · have hrec := ihk ((k + 1) / 2) (by omega) hk2
                  omega
                · have hkeq : (k + 1) / 2 = 1 := by omega
                  rw [hkeq]
                  norm_num
                  omega
          omega
        · have h1 : (m + 1) / 2 = 1 := by omega
          rw [h1]; norm_num; omega
      · rw [Nat.clog]; simp [hm]

def polyStrongRTarget (q : ℕ) (p_den p_c_err p_s_exp : Polynomial ℕ) : Polynomial ℕ :=
  let pEcInv := p_c_err + Polynomial.C 2
  let pEsLog := p_s_exp + Polynomial.C 1
  let pMom := Polynomial.C 4 * p_den * (Polynomial.C 1 + pEsLog)
  Polynomial.C (128 * 2 ^ q) * p_den ^ 2 * pEcInv +
    Polynomial.C (32 * 4 ^ q) * p_den ^ 2 * pMom

def polyStrongR (q : ℕ) (p_den p_c_err p_s_exp : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 2 * polyStrongRTarget q p_den p_c_err p_s_exp + Polynomial.C 1

def polyStrongT (q : ℕ) (pM p_den p_c_err : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C (128 * 4 ^ q) * pM ^ q * p_den ^ 2 * (p_c_err + Polynomial.C 2)

def polyStrongN (q : ℕ) (p_den p_c_err p_s_exp : Polynomial ℕ) : Polynomial ℕ :=
  let pEcInv := p_c_err + Polynomial.C 2
  let pEsLog := p_s_exp + Polynomial.C 1
  let pM0 := Polynomial.C (32 * 4 ^ q) * p_den *
    (Polynomial.C 2 * pEcInv + Polynomial.C 1 + pEsLog)
  Polynomial.C (4 * 4 ^ q) * p_den * pM0

def polyStrongWorkspace (q : ℕ)
    (pM pw pL p_den p_c_err p_s_exp : Polynomial ℕ) : Polynomial ℕ :=
  let pr0 := polyStrongRTarget q p_den p_c_err p_s_exp
  let pR := polyStrongR q p_den p_c_err p_s_exp
  let pT := polyStrongT q pM p_den p_c_err
  let pN := polyStrongN q p_den p_c_err p_s_exp
  let pC := pR * Polynomial.C q + pM
  let pDum := Polynomial.C q * pL + (pL + Polynomial.C 1 + pw) + Polynomial.C (2 * q)
  let pRsim := (pL + Polynomial.C 1 + pw) + Polynomial.C q * pL + Polynomial.C q + Polynomial.C 1
  let pDedup := pC * pL + pC * pC + pC +
    (pC + Polynomial.C 1) * (pC + Polynomial.C 1) + pC * pM +
    (Polynomial.C 2 * pL + Polynomial.C 1) + (pC + Polynomial.C 1)
  let pVerScr0 := Polynomial.C 1 +
    (Polynomial.C 2 * (Polynomial.C q * pL) + Polynomial.C 1) + Polynomial.C 1 +
    ((pL + Polynomial.C 1 + pw + Polynomial.C q * pL) + Polynomial.C 1) +
    Polynomial.C 1 + (pR + Polynomial.C 1)
  let pMwW := pr0 + pT * pDum + pT + pT + Polynomial.C 1 + Polynomial.C (2 * q)
  let pMwScr := (pr0 + Polynomial.C 1) + Polynomial.C q * pL +
    (Polynomial.C 2 * (Polynomial.C q * pL) + Polynomial.C 1) +
    (pT + Polynomial.C 1) + (Polynomial.C 2 * pL + Polynomial.C 1) + Polynomial.C 1 +
    Polynomial.C (2 * q + 1) + (pMwW + Polynomial.C 1)
  let p2N := Polynomial.C 2 * pN
  let pMwDef := p2N + p2N + (p2N + Polynomial.C 1) * (p2N + Polynomial.C 1)
  (Polynomial.C 2 + pR * pDum + pDedup + pR * pRsim + pVerScr0) + (pMwW + pMwScr + pMwDef)

def polySelectTemplateBound (q : ℕ) (pM pL pR : Polynomial ℕ) : Polynomial ℕ :=
  let pC := pR * Polynomial.C q + pM
  let pDedupComp :=
    pR * (Polynomial.C q * pL) + pM * pL +
      pC * (pC * (Polynomial.C 12 * pL + Polynomial.C 3)) +
      pC * (Polynomial.C 2 * (Polynomial.C 1 + pC * Polynomial.C 3) + Polynomial.C 1) +
      (Polynomial.C 1 + pC * ((pC + Polynomial.C 1) * Polynomial.C 4)) +
      pC * pC
  Polynomial.C 2 + pR * (Polynomial.C (q * 2) + Polynomial.C q * (Polynomial.C 1 + pL)) +
    (Polynomial.C 2 * pDedupComp + pC * (pC * pL))

def polyVerifyTemplateStrongBound (q : ℕ)
    (pM pw pL pr0 pR pT pN : Polynomial ℕ) : Polynomial ℕ :=
  let pMwW := pr0 + pT * (Polynomial.C q * pL + (pL + Polynomial.C 1 + pw) + Polynomial.C (2 * q)) +
    pT + pT + Polynomial.C 1 + Polynomial.C (2 * q)
  let pCompCur := pR * (Polynomial.C 2 * (pr0 + (Polynomial.C 1 + pr0 * Polynomial.C 3)) +
    Polynomial.C q * pL)
  let pPathHit := pT * (Polynomial.C 12 * (Polynomial.C q * pL) + Polynomial.C 3)
  let pFirstHit := pT * (Polynomial.C 2 * (Polynomial.C 1 + pT * Polynomial.C 3) + Polynomial.C 1)
  let pSelRef := pT * (Polynomial.C 1 + Polynomial.C (q * 3))
  let pRoutePf := Polynomial.C q * (pM * (Polynomial.C 2 * (Polynomial.C 12 * pL + Polynomial.C 3) +
    Polynomial.C 3))
  let pWStep := Polynomial.C 2 + pr0 +
    pT * (Polynomial.C (q * 2) + Polynomial.C q * (Polynomial.C 1 + pL) + Polynomial.C 1) +
    (Polynomial.C 2 * pCompCur + pPathHit + pFirstHit + pSelRef + pRoutePf) + Polynomial.C (q * 2)
  let pMeasGood := Polynomial.C (2 * (1 + (2 * q) * 3) + 1)
  let pMeasZero := Polynomial.C 2 * (Polynomial.C 1 + pMwW * Polynomial.C 3) + Polynomial.C 1
  let pDefStep := Polynomial.C 2 * pWStep + pMeasGood + pMeasZero
  let pm := Polynomial.C 2 * pN
  pm * pDefStep + pm * Polynomial.C 3 +
    (Polynomial.C 1 + pm * ((pm + Polynomial.C 1) * Polynomial.C 4)) + (pm + Polynomial.C 1)

def polyStrongGates (q : ℕ)
    (pM pw pL pGates p_den p_c_err p_s_exp : Polynomial ℕ) : Polynomial ℕ :=
  let pr0 := polyStrongRTarget q p_den p_c_err p_s_exp
  let pR := polyStrongR q p_den p_c_err p_s_exp
  let pT := polyStrongT q pM p_den p_c_err
  let pN := polyStrongN q p_den p_c_err p_s_exp
  (polySelectTemplateBound q pM pL pR +
    polyVerifyTemplateStrongBound q pM pw pL pr0 pR pT pN) *
    (Polynomial.C 1 + Polynomial.C 7 * pGates)

private lemma selectTemplatePolyBound_mono_strong (q : ℕ)
    {M₁ M₂ L₁ L₂ R₁ R₂ : ℕ} (hM : M₁ ≤ M₂) (hL : L₁ ≤ L₂) (hR : R₁ ≤ R₂) :
    Results.PerfectCompletenessQPCP.selectTemplatePolyBound M₁ q L₁ R₁ ≤
      Results.PerfectCompletenessQPCP.selectTemplatePolyBound M₂ q L₂ R₂ := by
  unfold Results.PerfectCompletenessQPCP.selectTemplatePolyBound
  dsimp only
  repeat first
    | apply Nat.add_le_add
    | apply Nat.mul_le_mul
    | exact hM | exact hL | exact hR | exact le_refl _

theorem compileStrongInstance_poly_bounds {q : ℕ}
    (p_s_num p_c_num p_den p_c_err p_s_exp pM pw pL pGates : Polynomial ℕ)
    (gen : List Bool → GateAdaptiveVerifier q)
    (x : List Bool)
    (hsc : p_s_num.eval x.length < p_c_num.eval x.length)
    (hcd : p_c_num.eval x.length ≤ p_den.eval x.length)
    (hM : (gen x).M ≤ pM.eval x.length)
    (hw : (gen x).w ≤ pw.eval x.length)
    (hL : (gen x).L ≤ pL.eval x.length)
    (hG : totalStageGates (gen x) ≤ pGates.eval x.length) :
    let G := compileStrongInstance p_s_num p_c_num p_den p_c_err p_s_exp gen x
    G.M = (gen x).M ∧
    G.w' ≤ (polyStrongWorkspace q pM pw pL p_den p_c_err p_s_exp).eval x.length ∧
    G.L' ≤ pL.eval x.length ∧
    G.selectGates.length + G.verifyGates.length ≤
      (polyStrongGates q pM pw pL pGates p_den p_c_err p_s_exp).eval x.length := by
  intro G
  let n := x.length
  let s_num := p_s_num.eval n
  let c_num := p_c_num.eval n
  let den := p_den.eval n
  let ec_err := p_c_err.eval n
  let es_exp := p_s_exp.eval n
  let r₀ := strongLogR q s_num c_num den ec_err es_exp
  let R := strongR q s_num c_num den ec_err es_exp
  let T := strongT q (gen x).M den ec_err
  let N_half := strongN q den ec_err es_exp
  let k_th := strongKThresh q s_num c_num den ec_err es_exp
  have hIG_le : strongInvGap s_num c_num den ≤ den := (strongInvGap_bounds hsc hcd).2.1
  have hRtgt_le : strongRTarget q s_num c_num den ec_err es_exp ≤
      (polyStrongRTarget q p_den p_c_err p_s_exp).eval n := by
    unfold strongRTarget strongMoment strongEcInv strongEsLog polyStrongRTarget
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, sq]
    repeat first
      | apply Nat.add_le_add
      | apply Nat.mul_le_mul
      | exact hIG_le | exact le_refl _
  have hr0_le : r₀ ≤ (polyStrongRTarget q p_den p_c_err p_s_exp).eval n :=
    le_trans (nat_clog2_le_self _) hRtgt_le
  have hR_le : 2 ^ r₀ ≤ (polyStrongR q p_den p_c_err p_s_exp).eval n := by
    calc 2 ^ r₀ ≤ 2 * strongRTarget q s_num c_num den ec_err es_exp + 1 :=
          two_pow_clog2_le _
      _ ≤ 2 * (polyStrongRTarget q p_den p_c_err p_s_exp).eval n + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 2 hRtgt_le) 1
      _ = (polyStrongR q p_den p_c_err p_s_exp).eval n := by
          simp [polyStrongR]
  have hT_le : T ≤ (polyStrongT q pM p_den p_c_err).eval n := by
    dsimp [T]
    unfold strongT strongEcInv polyStrongT
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
    exact Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM q)))
  have hN_eq : N_half = (polyStrongN q p_den p_c_err p_s_exp).eval n := by
    dsimp [N_half, den, ec_err, es_exp]
    unfold strongN strongM0 strongEcInv strongEsLog polyStrongN
    simp [Polynomial.eval_add, Polynomial.eval_mul]
  have hw_eval :
      strongWorkspacePolyBound q (pM.eval n) (pw.eval n) (pL.eval n)
        ((polyStrongRTarget q p_den p_c_err p_s_exp).eval n)
        ((polyStrongR q p_den p_c_err p_s_exp).eval n)
        ((polyStrongT q pM p_den p_c_err).eval n)
        ((polyStrongN q p_den p_c_err p_s_exp).eval n) =
      (polyStrongWorkspace q pM pw pL p_den p_c_err p_s_exp).eval n := by
    unfold strongWorkspacePolyBound polyStrongWorkspace
    simp [Polynomial.eval_add, Polynomial.eval_mul]
  have hsel_eval :
      Results.PerfectCompletenessQPCP.selectTemplatePolyBound (pM.eval n) q (pL.eval n)
        ((polyStrongR q p_den p_c_err p_s_exp).eval n) =
      (polySelectTemplateBound q pM pL (polyStrongR q p_den p_c_err p_s_exp)).eval n := by
    unfold Results.PerfectCompletenessQPCP.selectTemplatePolyBound polySelectTemplateBound
    simp [Polynomial.eval_add, Polynomial.eval_mul]
  have hver_eval :
      verifyTemplateStrongPolyBound q (pM.eval n) (pw.eval n) (pL.eval n)
        ((polyStrongRTarget q p_den p_c_err p_s_exp).eval n)
        ((polyStrongR q p_den p_c_err p_s_exp).eval n)
        ((polyStrongT q pM p_den p_c_err).eval n)
        ((polyStrongN q p_den p_c_err p_s_exp).eval n) =
      (polyVerifyTemplateStrongBound q pM pw pL
        (polyStrongRTarget q p_den p_c_err p_s_exp)
        (polyStrongR q p_den p_c_err p_s_exp)
        (polyStrongT q pM p_den p_c_err)
        (polyStrongN q p_den p_c_err p_s_exp)).eval n := by
    unfold verifyTemplateStrongPolyBound polyVerifyTemplateStrongBound
    simp [Polynomial.eval_add, Polynomial.eval_mul]
  refine ⟨rfl, ?_, hL, ?_⟩
  · calc G.w' = strongWorkspaceWidth (gen x).M q (gen x).w (gen x).L r₀ T N_half := rfl
      _ ≤ strongWorkspacePolyBound q (gen x).M (gen x).w (gen x).L r₀ (2 ^ r₀) T N_half :=
            strongWorkspaceWidth_le_polyBound _ _ _ _ _ _ _
      _ ≤ strongWorkspacePolyBound q (pM.eval n) (pw.eval n) (pL.eval n)
            ((polyStrongRTarget q p_den p_c_err p_s_exp).eval n)
            ((polyStrongR q p_den p_c_err p_s_exp).eval n)
            ((polyStrongT q pM p_den p_c_err).eval n)
            ((polyStrongN q p_den p_c_err p_s_exp).eval n) :=
            strongWorkspacePolyBound_mono q hM hw hL hr0_le hR_le hT_le (le_of_eq hN_eq)
      _ = (polyStrongWorkspace q pM pw pL p_den p_c_err p_s_exp).eval n := hw_eval
  · have h1 := compileGateStrong_selectGates_length_le r₀ T N_half k_th (gen x)
    have h2 := compileGateStrong_verifyGates_length_le r₀ T N_half k_th (gen x)
    have hsel_le :
        Results.PerfectCompletenessQPCP.selectTemplatePolyBound (gen x).M q (gen x).L (2 ^ r₀) ≤
          (polySelectTemplateBound q pM pL (polyStrongR q p_den p_c_err p_s_exp)).eval n := by
      rw [← hsel_eval]
      exact selectTemplatePolyBound_mono_strong q hM hL hR_le
    have hver_le :
        verifyTemplateStrongPolyBound q (gen x).M (gen x).w (gen x).L r₀ (2 ^ r₀) T N_half ≤
          (polyVerifyTemplateStrongBound q pM pw pL
            (polyStrongRTarget q p_den p_c_err p_s_exp)
            (polyStrongR q p_den p_c_err p_s_exp)
            (polyStrongT q pM p_den p_c_err)
            (polyStrongN q p_den p_c_err p_s_exp)).eval n := by
      rw [← hver_eval]
      exact verifyTemplateStrongPolyBound_mono q hM hw hL hr0_le hR_le hT_le (le_of_eq hN_eq)
    have hG1 : 1 + 7 * totalStageGates (gen x) ≤ 1 + 7 * pGates.eval n :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 7 hG) 1
    calc G.selectGates.length + G.verifyGates.length
        ≤ Results.PerfectCompletenessQPCP.selectTemplatePolyBound (gen x).M q (gen x).L (2 ^ r₀) *
            (1 + 7 * totalStageGates (gen x)) +
          verifyTemplateStrongPolyBound q (gen x).M (gen x).w (gen x).L r₀ (2 ^ r₀) T N_half *
            (1 + 7 * totalStageGates (gen x)) := Nat.add_le_add h1 h2
      _ = (Results.PerfectCompletenessQPCP.selectTemplatePolyBound (gen x).M q (gen x).L (2 ^ r₀) +
            verifyTemplateStrongPolyBound q (gen x).M (gen x).w (gen x).L r₀ (2 ^ r₀) T N_half) *
            (1 + 7 * totalStageGates (gen x)) := (Nat.add_mul _ _ _).symm
      _ ≤ ((polySelectTemplateBound q pM pL (polyStrongR q p_den p_c_err p_s_exp)).eval n +
            (polyVerifyTemplateStrongBound q pM pw pL
              (polyStrongRTarget q p_den p_c_err p_s_exp)
              (polyStrongR q p_den p_c_err p_s_exp)
              (polyStrongT q pM p_den p_c_err)
              (polyStrongN q p_den p_c_err p_s_exp)).eval n) *
            (1 + 7 * pGates.eval n) :=
            Nat.mul_le_mul (Nat.add_le_add hsel_le hver_le) hG1
      _ = (polyStrongGates q pM pw pL pGates p_den p_c_err p_s_exp).eval n := by
            unfold polyStrongGates
            simp [Polynomial.eval_add, Polynomial.eval_mul]

end TruthMines.Results.StrongErrorReductionQPCP
end
