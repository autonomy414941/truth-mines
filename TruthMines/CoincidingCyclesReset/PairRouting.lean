import TruthMines.CoincidingCyclesReset.TwoCycles

/-!
# Leaf-Cycle Peeling Induction and `4 n - 9` Global Unordered-Pair Routing

For any finite-state automaton `A` (`n = |Q| ≥ 3`) with a coinciding-cycle subalphabet `Γ`
consisting of proper cycles (`|S_a| < n` for all `a ∈ Γ`), every unordered pair `{p, q}` (`p ≠ q`)
can be routed to every unordered pair `{r, s}` (`r ≠ s`) by a `Γ`-word of length at most `4 n - 9`,
improving the `6 n` bound of Ruszil (DLT 2023, Lemma 5).
-/

namespace TruthMines.CoincidingCyclesReset

open Finset TruthMines.Core.Automata

section SubalphabetConnectivity

variable {Q α : Type*} {A : Automaton Q α}

/-- State reachability using only letters from `S`. -/
def ReachOn (A : Automaton Q α) (S : Finset α) (x y : Q) : Prop :=
  ∃ w : List α, WordIn (↑S : Set α) w ∧ A.eval x w = y

lemma reachOn_refl (S : Finset α) (x : Q) : ReachOn A S x x :=
  ⟨[], wordIn_nil _, rfl⟩

lemma reachOn_trans {S : Finset α} {x y z : Q}
    (hxy : ReachOn A S x y) (hyz : ReachOn A S y z) :
    ReachOn A S x z := by
  rcases hxy with ⟨u, hu, rfl⟩
  rcases hyz with ⟨v, hv, rfl⟩
  exact ⟨u ++ v, wordIn_append hu hv, by simp⟩

lemma reachOn_mono {S T : Finset α} (hSub : S ⊆ T) {x y : Q} (h : ReachOn A S x y) :
    ReachOn A T x y := by
  rcases h with ⟨w, hw, hEval⟩
  exact ⟨w, fun c hc => hSub (hw c hc), hEval⟩

variable [Fintype Q] [DecidableEq Q]

/-- Union of moved sets of a finite subalphabet `S`. -/
def covered (A : Automaton Q α) (S : Finset α) : Finset Q :=
  S.biUnion (fun a => movedSet A a)

lemma mem_covered_iff {S : Finset α} {q : Q} :
    q ∈ covered A S ↔ ∃ a ∈ S, q ∈ movedSet A a :=
  Finset.mem_biUnion

lemma eval_eq_self_of_not_mem_covered {S : Finset α} {q : Q} (hq : q ∉ covered A S)
    {w : List α} (hw : WordIn (↑S : Set α) w) :
    A.eval q w = q := by
  induction w with
  | nil => rfl
  | cons c rest ih =>
      have hcS : c ∈ S := hw c List.mem_cons_self
      have hqNotC : q ∉ movedSet A c := fun hMem => hq (mem_covered_iff.mpr ⟨c, hcS, hMem⟩)
      rw [Automaton.eval_cons, step_eq_self_of_not_mem_movedSet A hqNotC]
      exact ih (fun d hd => hw d (List.mem_cons_of_mem c hd))

lemma eval_mem_covered {S : Finset α} (hSingle : ∀ c ∈ S, IsSingleCycle A c)
    {q : Q} (hq : q ∈ covered A S) {w : List α} (hw : WordIn (↑S : Set α) w) :
    A.eval q w ∈ covered A S := by
  induction w generalizing q with
  | nil => exact hq
  | cons c rest ih =>
      have hcS : c ∈ S := hw c List.mem_cons_self
      have hStep : A.step q c ∈ covered A S := by
        by_cases hqC : q ∈ movedSet A c
        · exact mem_covered_iff.mpr ⟨c, hcS, (hSingle c hcS).step_mem_of_mem hqC⟩
        · rwa [step_eq_self_of_not_mem_movedSet A hqC]
      exact ih hStep (fun d hd => hw d (List.mem_cons_of_mem c hd))

lemma reachOn_symm {S : Finset α} (hSingle : ∀ c ∈ S, IsSingleCycle A c)
    {x y : Q} (h : ReachOn A S x y) :
    ReachOn A S y x := by
  rcases h with ⟨w, hw, rfl⟩
  induction w generalizing x with
  | nil => exact reachOn_refl S x
  | cons c rest ih =>
      have hcS : c ∈ S := hw c List.mem_cons_self
      have hc : IsSingleCycle A c := hSingle c hcS
      have hBack : ReachOn A S (A.eval (A.step x c) rest) (A.step x c) :=
        ih (fun d hd => hw d (List.mem_cons_of_mem c hd))
      let invWord := List.replicate ((movedSet A c).card - 1) c
      have hStepBack : ReachOn A S (A.step x c) x := by
        refine ⟨invWord, wordIn_replicate hcS _, ?_⟩
        rw [eval_replicate, ← iterStep_succ_left]
        have hm : (movedSet A c).card - 1 + 1 = (movedSet A c).card := by
          have := hc.two_le; omega
        rw [hm, hc.iterStep_period x]
      exact reachOn_trans hBack hStepBack

/-- Cycle-intersection chain inside `S`. -/
inductive IsChain (A : Automaton Q α) (S : Finset α) : α → α → List α → Prop
  | refl {a : α} (ha : a ∈ S) : IsChain A S a a []
  | step {a c b : α} {rest : List α} (ha : a ∈ S)
      (hInter : (movedSet A a ∩ movedSet A c).Nonempty)
      (hRest : IsChain A S c b rest) : IsChain A S a b (c :: rest)

lemma isChain_of_reachOn {S : Finset α} (hSingle : ∀ c ∈ S, IsSingleCycle A c)
    {a b : α} (ha : a ∈ S) (hb : b ∈ S)
    {x y : Q} (hx : x ∈ movedSet A a) (hy : y ∈ movedSet A b)
    (hReach : ReachOn A S x y) :
    ∃ L : List α, IsChain A S a b L := by
  rcases hReach with ⟨w, hw, hEval⟩
  induction w generalizing a x with
  | nil =>
      simp only [Automaton.eval_nil] at hEval
      subst hEval
      exact ⟨[b], IsChain.step ha ⟨x, Finset.mem_inter.mpr ⟨hx, hy⟩⟩ (IsChain.refl hb)⟩
  | cons c rest ih =>
      have hcS : c ∈ S := hw c List.mem_cons_self
      have hRestW : WordIn (↑S : Set α) rest := fun d hd => hw d (List.mem_cons_of_mem c hd)
      by_cases hxC : x ∈ movedSet A c
      · have hStepC : A.step x c ∈ movedSet A c := (hSingle c hcS).step_mem_of_mem hxC
        rcases ih hcS hStepC hRestW hEval with ⟨L, hL⟩
        exact ⟨c :: L, IsChain.step ha ⟨x, Finset.mem_inter.mpr ⟨hx, hxC⟩⟩ hL⟩
      · rw [Automaton.eval_cons, step_eq_self_of_not_mem_movedSet A hxC] at hEval
        exact ih ha hx hRestW hEval

lemma reachOn_of_isChain {S : Finset α} (hSingle : ∀ c ∈ S, IsSingleCycle A c)
    {a b : α} {L : List α} (hChain : IsChain A S a b L) :
    ∀ {x y : Q}, x ∈ movedSet A a → y ∈ movedSet A b → ReachOn A S x y := by
  induction hChain with
  | @refl a ha =>
      intro x y hx hy
      rcases (hSingle a ha).exists_lt_iterStep_eq hx hy with ⟨t, _, hEq⟩
      exact ⟨List.replicate t a, wordIn_replicate ha t, by rw [eval_replicate, hEq]⟩
  | @step a c b rest ha hInter _ ih =>
      intro x y hx hy
      rcases hInter with ⟨z, hz⟩
      rcases Finset.mem_inter.mp hz with ⟨hzA, hzC⟩
      rcases (hSingle a ha).exists_lt_iterStep_eq hx hzA with ⟨t, _, hEq⟩
      have hxz : ReachOn A S x z :=
        ⟨List.replicate t a, wordIn_replicate ha t, by rw [eval_replicate, hEq]⟩
      exact reachOn_trans hxz (ih hzC hy)

/-- Any chain from `u` to `v ≠ u` in `S` witnesses a cycle `c ∈ S` with `c ≠ v` whose moved set
intersects `movedSet A v`. -/
lemma IsChain.exists_ne_inter {S : Finset α} {u v : α} {L : List α}
    (hChain : IsChain A S u v L) (hNe : u ≠ v) :
    ∃ c ∈ S, c ≠ v ∧ (movedSet A v ∩ movedSet A c).Nonempty := by
  induction hChain with
  | refl _ => exact False.elim (hNe rfl)
  | @step x c b _ hx hInter _ ih =>
      by_cases hcb : c = b
      · subst hcb
        exact ⟨x, hx, hNe, by simpa [Finset.inter_comm] using hInter⟩
      · exact ih hcb

lemma isChain_erase_of_not_mem [DecidableEq α] {S : Finset α} {a u v : α} {L : List α}
    (hChain : IsChain A S u v L) (hu : u ≠ a) (hNotMem : a ∉ L) :
    IsChain A (S.erase a) u v L := by
  induction hChain with
  | @refl x hx =>
      exact IsChain.refl (Finset.mem_erase.mpr ⟨hu, hx⟩)
  | @step x c b rest hx hInter _ ih =>
      have hcNe : c ≠ a := fun hEq => hNotMem (hEq ▸ List.mem_cons_self)
      have hRestNot : a ∉ rest := fun hMem => hNotMem (List.mem_cons_of_mem c hMem)
      exact IsChain.step (Finset.mem_erase.mpr ⟨hu, hx⟩) hInter (ih hcNe hRestNot)

lemma prefix_chain_of_mem {S : Finset α} {u v a : α} {L : List α}
    (hChain : IsChain A S u v L) (ha : a ∈ L) (hv : v ≠ a) :
    ∃ L₁ : List α, L₁.length < L.length ∧ IsChain A S u a L₁ := by
  induction hChain with
  | refl _ => cases ha
  | @step x c b rest hx hInter hRest ih =>
      rcases List.mem_cons.mp ha with rfl | hInRest
      · cases hRest with
        | refl _ => exact False.elim (hv rfl)
        | step hc _ _ =>
            exact ⟨[a], by simp, IsChain.step hx hInter (IsChain.refl hc)⟩
      · rcases ih hInRest hv with ⟨L₁, hLt, hSub⟩
        exact ⟨c :: L₁, by simp; omega, IsChain.step hx hInter hSub⟩

/-- In any connected cycle family `S` with `2 ≤ S.card` and root `r ∈ S`, choosing a cycle
`a ∈ S \ {r}` of maximum chain distance from `r` yields a non-cut-cycle `a ≠ r`: `S.erase a`
remains connected on `covered A (S.erase a)` and `movedSet A a` intersects
`covered A (S.erase a)`. -/
lemma exists_nonCut_cycle_ne [DecidableEq α] {S : Finset α}
    (hSingle : ∀ c ∈ S, IsSingleCycle A c)
    (hCard : 2 ≤ S.card)
    (hConn : ∀ x ∈ covered A S, ∀ y ∈ covered A S, ReachOn A S x y)
    {r : α} (hr : r ∈ S) :
    ∃ a ∈ S, a ≠ r ∧
      (∀ x ∈ covered A (S.erase a), ∀ y ∈ covered A (S.erase a), ReachOn A (S.erase a) x y) ∧
      (movedSet A a ∩ covered A (S.erase a)).Nonempty := by
  have hEraseNonempty : (S.erase r).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hr]; omega
  have hChainExists : ∀ b ∈ S, ({n : ℕ | ∃ L : List α, L.length = n ∧ IsChain A S r b L}).Nonempty := by
    intro b hb
    rcases Finset.card_pos.mp (hSingle r hr).card_pos with ⟨xr, hxr⟩
    rcases Finset.card_pos.mp (hSingle b hb).card_pos with ⟨yb, hyb⟩
    have hReach := hConn xr (mem_covered_iff.mpr ⟨r, hr, hxr⟩) yb (mem_covered_iff.mpr ⟨b, hb, hyb⟩)
    rcases isChain_of_reachOn hSingle hr hb hxr hyb hReach with ⟨L, hL⟩
    exact ⟨L.length, L, rfl, hL⟩
  let dist : α → ℕ := fun b => sInf {n : ℕ | ∃ L : List α, L.length = n ∧ IsChain A S r b L}
  rcases Finset.exists_max_image (S.erase r) dist hEraseNonempty with ⟨a, haErase, haMax⟩
  have haS : a ∈ S := Finset.mem_of_mem_erase haErase
  have haNeR : a ≠ r := (Finset.mem_erase.mp haErase).1
  have hSingle' : ∀ c ∈ S.erase a, IsSingleCycle A c :=
    fun c hc => hSingle c (Finset.mem_of_mem_erase hc)
  have hChainToErase : ∀ b ∈ S.erase a, ∃ L : List α, IsChain A (S.erase a) r b L := by
    intro b hbErase
    have hbS : b ∈ S := Finset.mem_of_mem_erase hbErase
    have hbNeA : b ≠ a := (Finset.mem_erase.mp hbErase).1
    rcases Nat.sInf_mem (hChainExists b hbS) with ⟨L, hLen, hChain⟩
    have hNotInL : a ∉ L := by
      intro haInL
      rcases prefix_chain_of_mem hChain haInL hbNeA with ⟨L₁, hLt, hSub⟩
      have hDistA : dist a ≤ L₁.length := Nat.sInf_le ⟨L₁, rfl, hSub⟩
      have hDistB : L.length = dist b := hLen
      by_cases hbR : b = r
      · subst hbR
        have hZero : dist b ≤ 0 := Nat.sInf_le ⟨[], rfl, IsChain.refl hr⟩
        omega
      · have hMaxB : dist b ≤ dist a := haMax b (Finset.mem_erase.mpr ⟨hbR, hbS⟩)
        omega
    exact ⟨L, isChain_erase_of_not_mem hChain haNeR.symm hNotInL⟩
  refine ⟨a, haS, haNeR, ?_, ?_⟩
  · intro x hx y hy
    rcases mem_covered_iff.mp hx with ⟨bx, hbx, hxMem⟩
    rcases mem_covered_iff.mp hy with ⟨byy, hby, hyMem⟩
    rcases Finset.card_pos.mp (hSingle r hr).card_pos with ⟨zr, hzr⟩
    rcases hChainToErase bx hbx with ⟨Lx, hLx⟩
    rcases hChainToErase byy hby with ⟨Ly, hLy⟩
    have hrx : ReachOn A (S.erase a) zr x := reachOn_of_isChain hSingle' hLx hzr hxMem
    have hry : ReachOn A (S.erase a) zr y := reachOn_of_isChain hSingle' hLy hzr hyMem
    exact reachOn_trans (reachOn_symm hSingle' hrx) hry
  · rcases Nat.sInf_mem (hChainExists a haS) with ⟨La, _, hChainA⟩
    rcases hChainA.exists_ne_inter haNeR.symm with ⟨c, hcS, hcNeA, ⟨z, hz⟩⟩
    rcases Finset.mem_inter.mp hz with ⟨hzA, hzC⟩
    exact ⟨z, Finset.mem_inter.mpr
      ⟨hzA, mem_covered_iff.mpr ⟨c, Finset.mem_erase.mpr ⟨hcNeA, hcS⟩, hzC⟩⟩⟩

/-- In any connected cycle family `S` with `2 ≤ S.card`, there exists a non-cut-cycle `a ∈ S`. -/
lemma exists_nonCut_cycle [DecidableEq α] {S : Finset α}
    (hSingle : ∀ c ∈ S, IsSingleCycle A c)
    (hCard : 2 ≤ S.card)
    (hConn : ∀ x ∈ covered A S, ∀ y ∈ covered A S, ReachOn A S x y) :
    ∃ a ∈ S,
      (∀ x ∈ covered A (S.erase a), ∀ y ∈ covered A (S.erase a), ReachOn A (S.erase a) x y) ∧
      (movedSet A a ∩ covered A (S.erase a)).Nonempty := by
  rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨r, hr⟩
  rcases exists_nonCut_cycle_ne hSingle hCard hConn hr with ⟨a, haS, _, hConn', hInter⟩
  exact ⟨a, haS, hConn', hInter⟩

/-- An irredundant connected finite family of proper coinciding cycles on `covered A S`. -/
structure IsIrredundantConnected (A : Automaton Q α) (S : Finset α) : Prop where
  single : ∀ c ∈ S, IsSingleCycle A c
  coincide :
    ∀ a ∈ S, ∀ b ∈ S,
      0 < (movedSet A a ∩ movedSet A b).card →
        (∃ qa ∈ movedSet A a ∩ movedSet A b,
          movedSet A a ∩ movedSet A b =
            cycleArc A a qa (movedSet A a ∩ movedSet A b).card) ∧
        (∃ qb ∈ movedSet A a ∩ movedSet A b,
          movedSet A a ∩ movedSet A b =
            cycleArc A b qb (movedSet A a ∩ movedSet A b).card)
  proper : ∀ c ∈ S, (movedSet A c).card < (covered A S).card
  conn : ∀ x ∈ covered A S, ∀ y ∈ covered A S, ReachOn A S x y
  irredundant :
    ∀ T : Finset α, T ⊂ S → covered A T = covered A S →
      ¬ (∀ x ∈ covered A T, ∀ y ∈ covered A T, ReachOn A T x y)

lemma IsIrredundantConnected.two_le_card {S : Finset α} (H : IsIrredundantConnected A S)
    (hNonempty : S.Nonempty) :
    2 ≤ S.card := by
  rcases hNonempty with ⟨c, hc⟩
  have hPos : 1 ≤ S.card := Finset.card_pos.mpr ⟨c, hc⟩
  by_contra hLt
  have hOne : S.card = 1 := by omega
  rcases Finset.card_eq_one.mp hOne with ⟨a, rfl⟩
  have ha : a ∈ ({a} : Finset α) := Finset.mem_singleton_self a
  have hCov : covered A {a} = movedSet A a := by simp [covered]
  have hProp := H.proper a ha
  rw [hCov] at hProp
  exact Nat.lt_irrefl _ hProp

lemma IsIrredundantConnected.three_le_covered {S : Finset α} (H : IsIrredundantConnected A S)
    (hNonempty : S.Nonempty) :
    3 ≤ (covered A S).card := by
  rcases hNonempty with ⟨c, hc⟩
  have hTwo := (H.single c hc).two_le
  have hLt := H.proper c hc
  omega

lemma covered_invAutomaton {S : Finset α} (hSingle : ∀ c ∈ S, IsSingleCycle A c) :
    covered (invAutomaton A) S = covered A S := by
  ext q
  simp only [mem_covered_iff]
  constructor <;> rintro ⟨a, ha, hq⟩ <;> refine ⟨a, ha, ?_⟩
  · rwa [movedSet_invAutomaton (hSingle a ha)] at hq
  · rwa [movedSet_invAutomaton (hSingle a ha)]

lemma reachOn_invAutomaton_iff {S : Finset α} (hSingle : ∀ c ∈ S, IsSingleCycle A c)
    {x y : Q} :
    ReachOn (invAutomaton A) S x y ↔ ReachOn A S y x := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hW : ∀ c ∈ w, IsSingleCycle A c := fun c hc => hSingle c (hw c hc)
    exact ⟨w.reverse, wordIn_reverse hw, eval_invAutomaton_reverse hW x⟩
  · rintro ⟨w, hw, rfl⟩
    have hW : ∀ c ∈ w, IsSingleCycle A c := fun c hc => hSingle c (hw c hc)
    exact ⟨w.reverse, wordIn_reverse hw, invAutomaton_eval_reverse hW y⟩

lemma IsIrredundantConnected.toInv {S : Finset α} (H : IsIrredundantConnected A S) :
    IsIrredundantConnected (invAutomaton A) S := by
  have hCov := covered_invAutomaton H.single
  refine ⟨fun c hc => (H.single c hc).invAutomaton, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hPos
    have hMa := movedSet_invAutomaton (H.single a ha)
    have hMb := movedSet_invAutomaton (H.single b hb)
    rw [hMa, hMb] at hPos ⊢
    rcases H.coincide a ha b hb hPos with ⟨⟨qa, _, hArcA⟩, ⟨qb, _, hArcB⟩⟩
    let k := (movedSet A a ∩ movedSet A b).card
    refine ⟨⟨iterStep A a (k - 1) qa, ?_, ?_⟩, ⟨iterStep A b (k - 1) qb, ?_, ?_⟩⟩
    · rw [hArcA]; exact (mem_cycleArc A).mpr ⟨k - 1, by omega, rfl⟩
    · rw [invAutomaton_cycleArc_eq (H.single a ha) qa hPos, ← hArcA]
    · rw [hArcB]; exact (mem_cycleArc A).mpr ⟨k - 1, by omega, rfl⟩
    · rw [invAutomaton_cycleArc_eq (H.single b hb) qb hPos, ← hArcB]
  · intro c hc
    rw [movedSet_invAutomaton (H.single c hc), hCov]
    exact H.proper c hc
  · intro x hx y hy
    rw [hCov] at hx hy
    exact (reachOn_invAutomaton_iff H.single).mpr (H.conn y hy x hx)
  · intro T hTS hCovT hConnT
    have hSub : T ⊆ S := hTS.subset
    have hSingleT : ∀ c ∈ T, IsSingleCycle A c := fun c hc => H.single c (hSub hc)
    have hCovTEq : covered A T = covered A S := by
      rw [← covered_invAutomaton hSingleT, hCovT, hCov]
    apply H.irredundant T hTS hCovTEq
    intro x hx y hy
    have hx' : x ∈ covered (invAutomaton A) T := by rwa [covered_invAutomaton hSingleT]
    have hy' : y ∈ covered (invAutomaton A) T := by rwa [covered_invAutomaton hSingleT]
    exact (reachOn_invAutomaton_iff hSingleT).mp (hConnT y hy' x hx')

lemma IsIrredundantConnected.peel_ne [DecidableEq α] {S : Finset α}
    (H : IsIrredundantConnected A S) (hCard : 3 ≤ S.card) {r : α} (hr : r ∈ S) :
    ∃ a ∈ S, a ≠ r ∧
      IsIrredundantConnected A (S.erase a) ∧
      (movedSet A a ∩ covered A (S.erase a)).Nonempty ∧
      (covered A S \ covered A (S.erase a)).Nonempty ∧
      (covered A (S.erase a) \ movedSet A a).Nonempty := by
  rcases exists_nonCut_cycle_ne H.single (by omega) H.conn hr with ⟨a, haS, haNeR, hConn', hInter⟩
  have hSubS' : S.erase a ⊂ S := Finset.erase_ssubset haS
  have hCardS' : 2 ≤ (S.erase a).card := by
    rw [Finset.card_erase_of_mem haS]; omega
  have hCovUnion : covered A S = covered A (S.erase a) ∪ movedSet A a := by
    ext q
    simp only [mem_covered_iff, Finset.mem_union]
    constructor
    · rintro ⟨c, hcS, hq⟩
      by_cases hca : c = a
      · exact Or.inr (hca ▸ hq)
      · exact Or.inl ⟨c, Finset.mem_erase.mpr ⟨hca, hcS⟩, hq⟩
    · rintro (⟨c, hcS', hq⟩ | hqA)
      · exact ⟨c, Finset.mem_of_mem_erase hcS', hq⟩
      · exact ⟨a, haS, hqA⟩
  have hSdiffPos : (covered A S \ covered A (S.erase a)).Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmpty
    have hCovEq : covered A (S.erase a) = covered A S :=
      Finset.Subset.antisymm (by rw [hCovUnion]; exact Finset.subset_union_left) hEmpty
    exact H.irredundant (S.erase a) hSubS' hCovEq hConn'
  have hUdiffPos : (covered A (S.erase a) \ movedSet A a).Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmpty
    have hCovEq : covered A S = movedSet A a := by
      rw [hCovUnion, Finset.union_eq_right.mpr hEmpty]
    have hLt := H.proper a haS
    rw [hCovEq] at hLt
    exact Nat.lt_irrefl _ hLt
  have hIrred' : ∀ T : Finset α, T ⊂ S.erase a → covered A T = covered A (S.erase a) →
      ¬ (∀ x ∈ covered A T, ∀ y ∈ covered A T, ReachOn A T x y) := by
    intro T hTS' hCovT hConnT
    let Text := insert a T
    have haNotS' : a ∉ S.erase a := Finset.notMem_erase a S
    have haNotT : a ∉ T := fun hIn => haNotS' (hTS'.subset hIn)
    have hTextSub : Text ⊂ S := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hcT
        · exact haS
        · exact Finset.mem_of_mem_erase (hTS'.subset hcT)
      · intro hEq
        have hCardIns : Text.card = T.card + 1 := Finset.card_insert_of_notMem haNotT
        have hTLt : T.card < (S.erase a).card := Finset.card_lt_card hTS'
        have hEr : (S.erase a).card + 1 = S.card :=
          Finset.card_erase_add_one haS
        have hEqCard : Text.card = S.card := congrArg Finset.card hEq
        omega
    have hCovText : covered A Text = covered A S := by
      have hIns : covered A Text = movedSet A a ∪ covered A T := by
        ext q; simp [Text, covered]
      rw [hIns, hCovT, hCovUnion, Finset.union_comm]
    apply H.irredundant Text hTextSub hCovText
    intro x hx y hy
    rw [hCovText, hCovUnion] at hx hy
    rcases hInter with ⟨g, hg⟩
    rcases Finset.mem_inter.mp hg with ⟨hgA, hgU'⟩
    have hgT : g ∈ covered A T := hCovT.symm ▸ hgU'
    have to_g : ∀ z ∈ covered A (S.erase a) ∪ movedSet A a, ReachOn A Text z g := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzU' | hzA
      · have hzT : z ∈ covered A T := hCovT.symm ▸ hzU'
        exact reachOn_mono (Finset.subset_insert a T) (hConnT z hzT g hgT)
      · rcases (H.single a haS).exists_lt_iterStep_eq hzA hgA with ⟨t, _, hEq⟩
        exact ⟨List.replicate t a,
          wordIn_replicate (Finset.mem_insert_self a T) t, by rw [eval_replicate, hEq]⟩
    have hSingleText : ∀ c ∈ Text, IsSingleCycle A c :=
      fun c hc => H.single c (hTextSub.subset hc)
    exact reachOn_trans (to_g x hx) (reachOn_symm hSingleText (to_g y hy))
  have hProper' : ∀ c ∈ S.erase a, (movedSet A c).card < (covered A (S.erase a)).card := by
    intro c hcS'
    have hcS : c ∈ S := Finset.mem_of_mem_erase hcS'
    have hSubC : movedSet A c ⊆ covered A (S.erase a) :=
      fun q hq => mem_covered_iff.mpr ⟨c, hcS', hq⟩
    have hLeC : (movedSet A c).card ≤ (covered A (S.erase a)).card := Finset.card_le_card hSubC
    by_contra hNotLt
    have hEqCard : (movedSet A c).card = (covered A (S.erase a)).card := by omega
    have hEqSet : movedSet A c = covered A (S.erase a) :=
      Finset.eq_of_subset_of_card_le hSubC hEqCard.ge
    have hSsub : ({c} : Finset α) ⊂ S.erase a := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.singleton_subset_iff.mpr hcS', ?_⟩
      intro hEq
      have : ({c} : Finset α).card = (S.erase a).card := congrArg Finset.card hEq
      simp only [Finset.card_singleton] at this
      omega
    have hCovSingle : covered A {c} = covered A (S.erase a) := by simp [covered, hEqSet]
    apply hIrred' {c} hSsub hCovSingle
    intro x hx y hy
    rw [hCovSingle, ← hEqSet] at hx hy
    rcases (H.single c hcS).exists_lt_iterStep_eq hx hy with ⟨t, _, hEq⟩
    exact ⟨List.replicate t c, wordIn_replicate (Finset.mem_singleton_self c) t,
      by rw [eval_replicate, hEq]⟩
  refine ⟨a, haS, haNeR, ?_, hInter, hSdiffPos, hUdiffPos⟩
  exact ⟨fun c hc => H.single c (Finset.mem_of_mem_erase hc),
    fun b hb c hc => H.coincide b (Finset.mem_of_mem_erase hb) c (Finset.mem_of_mem_erase hc),
    hProper', hConn', hIrred'⟩

lemma IsIrredundantConnected.peel [DecidableEq α] {S : Finset α}
    (H : IsIrredundantConnected A S) (hCard : 3 ≤ S.card) :
    ∃ a ∈ S,
      IsIrredundantConnected A (S.erase a) ∧
      (movedSet A a ∩ covered A (S.erase a)).Nonempty ∧
      (covered A S \ covered A (S.erase a)).Nonempty ∧
      (covered A (S.erase a) \ movedSet A a).Nonempty := by
  rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨r, hr⟩
  rcases H.peel_ne hCard hr with ⟨a, haS, _, H', hInter, hSdiff, hUdiff⟩
  exact ⟨a, haS, H', hInter, hSdiff, hUdiff⟩

/-- Single-state routing inside `covered A S'` uses at most `(covered A S').card - 1` letters. -/
lemma exists_shortest_reachOn_le {S' : Finset α}
    (hSingle' : ∀ c ∈ S', IsSingleCycle A c)
    (hConn' : ∀ x ∈ covered A S', ∀ y ∈ covered A S', ReachOn A S' x y)
    {u v : Q} (hu : u ∈ covered A S') (hv : v ∈ covered A S') :
    ∃ w : List α, WordIn (↑S' : Set α) w ∧
      w.length ≤ (covered A S').card - 1 ∧
      A.eval u w = v := by
  let good : Set ℕ :=
    {n | ∃ w : List α, w.length = n ∧ WordIn (↑S' : Set α) w ∧ A.eval u w = v}
  have hNonempty : good.Nonempty := by
    rcases hConn' u hu v hv with ⟨w, hw, hEval⟩
    exact ⟨w.length, w, rfl, hw, hEval⟩
  rcases Nat.sInf_mem hNonempty with ⟨best, hBestLen, hwBest, hDstBest⟩
  refine ⟨best, hwBest, ?_, hDstBest⟩
  by_contra hGt
  have hPosCard : 1 ≤ (covered A S').card := Finset.card_pos.mpr ⟨u, hu⟩
  have hLtLen : (covered A S').card < best.length + 1 := by omega
  have prefix_mem : ∀ i : Fin (best.length + 1),
      A.eval u (best.take i.val) ∈ covered A S' := by
    intro i
    have hTakeIn : WordIn (↑S' : Set α) (best.take i.val) :=
      fun c hc => hwBest c (List.mem_of_mem_take hc)
    exact eval_mem_covered hSingle' hu hTakeIn
  have hCardLt :
      Fintype.card {z : Q // z ∈ covered A S'} < Fintype.card (Fin (best.length + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact hLtLen
  obtain ⟨i, j, hne, hEqSub⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt
      (fun idx : Fin (best.length + 1) => ⟨A.eval u (best.take idx.val), prefix_mem idx⟩) hCardLt
  have hEqState : A.eval u (best.take i.val) = A.eval u (best.take j.val) :=
    congrArg Subtype.val hEqSub
  have splice : ∀ {lo hi : ℕ}, lo < hi → hi ≤ best.length →
      A.eval u (best.take lo) = A.eval u (best.take hi) → False := by
    intro lo hi hlt hhi hSame
    let shorter := best.take lo ++ best.drop hi
    have hShorterIn : WordIn (↑S' : Set α) shorter :=
      wordIn_append (fun c hc => hwBest c (List.mem_of_mem_take hc))
        (fun c hc => hwBest c (List.mem_of_mem_drop hc))
    have hEvalShorter : A.eval u shorter = A.eval u best := by
      dsimp [shorter]
      rw [Automaton.eval_append, hSame, ← Automaton.eval_append, List.take_append_drop]
    have hShorterLen : shorter.length < best.length := by
      dsimp [shorter]
      rw [List.length_append, List.length_take_of_le (by omega), List.length_drop]
      omega
    have hLeMin : sInf good ≤ shorter.length :=
      Nat.sInf_le ⟨shorter, rfl, hShorterIn, hEvalShorter.trans hDstBest⟩
    omega
  rcases lt_trichotomy i.val j.val with hlt | hEq | hgt
  · exact splice hlt (Nat.le_of_lt_succ j.isLt) hEqState
  · exact hne (Fin.ext hEq)
  · exact splice hgt (Nat.le_of_lt_succ i.isLt) hEqState.symm

/-- Escape `movedSet A a ∩ U'` into `U' \ movedSet A a` using only `S'`-words of length at most
`(movedSet A a ∩ U').card`. -/
lemma exists_park_out_of_cycle {S' : Finset α} {a : α}
    (hSingle' : ∀ c ∈ S', IsSingleCycle A c)
    (hConn' : ∀ x ∈ covered A S', ∀ y ∈ covered A S', ReachOn A S' x y)
    (hOut : (covered A S' \ movedSet A a).Nonempty)
    {u : Q} (hu : u ∈ covered A S') :
    ∃ w : List α, WordIn (↑S' : Set α) w ∧
      w.length ≤ (movedSet A a ∩ covered A S').card ∧
      A.eval u w ∈ covered A S' \ movedSet A a := by
  let good : Set ℕ :=
    {n | ∃ w : List α, w.length = n ∧ WordIn (↑S' : Set α) w ∧
      A.eval u w ∈ covered A S' \ movedSet A a}
  have hNonempty : good.Nonempty := by
    rcases hOut with ⟨dst, hDst⟩
    rcases hConn' u hu dst (Finset.mem_sdiff.mp hDst).1 with ⟨w, hw, hEval⟩
    exact ⟨w.length, w, rfl, hw, hEval ▸ hDst⟩
  rcases Nat.sInf_mem hNonempty with ⟨best, hBestLen, hwBest, hDstBest⟩
  refine ⟨best, hwBest, ?_, hDstBest⟩
  by_contra hGt
  have hGt' : (movedSet A a ∩ covered A S').card < best.length := not_le.mp hGt
  have prefix_in_inter : ∀ i : Fin best.length,
      A.eval u (best.take i.val) ∈ movedSet A a ∩ covered A S' := by
    intro i
    have hTakeIn : WordIn (↑S' : Set α) (best.take i.val) :=
      fun c hc => hwBest c (List.mem_of_mem_take hc)
    have hInU' : A.eval u (best.take i.val) ∈ covered A S' :=
      eval_mem_covered hSingle' hu hTakeIn
    have hInA : A.eval u (best.take i.val) ∈ movedSet A a := by
      by_contra hNotA
      have hShorterLen : (best.take i.val).length < best.length := by
        rw [List.length_take_of_le (Nat.le_of_lt i.isLt)]
        exact i.isLt
      have hLeMin : sInf good ≤ (best.take i.val).length :=
        Nat.sInf_le ⟨best.take i.val, rfl, hTakeIn, Finset.mem_sdiff.mpr ⟨hInU', hNotA⟩⟩
      omega
    exact Finset.mem_inter.mpr ⟨hInA, hInU'⟩
  have hCardLt :
      Fintype.card {z : Q // z ∈ movedSet A a ∩ covered A S'} < Fintype.card (Fin best.length) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact hGt'
  obtain ⟨i, j, hne, hEqSub⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt
      (fun idx : Fin best.length => ⟨A.eval u (best.take idx.val), prefix_in_inter idx⟩) hCardLt
  have hEqState : A.eval u (best.take i.val) = A.eval u (best.take j.val) :=
    congrArg Subtype.val hEqSub
  have splice : ∀ {lo hi : ℕ}, lo < hi → hi < best.length →
      A.eval u (best.take lo) = A.eval u (best.take hi) → False := by
    intro lo hi hlt hhi hSame
    let shorter := best.take lo ++ best.drop hi
    have hShorterIn : WordIn (↑S' : Set α) shorter :=
      wordIn_append (fun c hc => hwBest c (List.mem_of_mem_take hc))
        (fun c hc => hwBest c (List.mem_of_mem_drop hc))
    have hEvalShorter : A.eval u shorter = A.eval u best := by
      dsimp [shorter]
      rw [Automaton.eval_append, hSame, ← Automaton.eval_append, List.take_append_drop]
    have hShorterLen : shorter.length < best.length := by
      dsimp [shorter]
      rw [List.length_append, List.length_take_of_le (by omega), List.length_drop]
      omega
    have hLeMin : sInf good ≤ shorter.length :=
      Nat.sInf_le ⟨shorter, rfl, hShorterIn, hEvalShorter ▸ hDstBest⟩
    omega
  rcases lt_trichotomy i.val j.val with hlt | hEq | hgt
  · exact splice hlt j.isLt hEqState
  · exact hne (Fin.ext hEq)
  · exact splice hgt i.isLt hEqState.symm

/-- First positive hitting time from `z ∈ S_a \ U'` into `U'` along `a`, bounded by `|S_a \ U'|`. -/
lemma exists_first_hit_le {U' : Finset Q} {a : α} (hCa : IsSingleCycle A a)
    (hInter : (movedSet A a ∩ U').Nonempty)
    {z : Q} (hz : z ∈ movedSet A a \ U') :
    ∃ t : ℕ, 0 < t ∧ t ≤ (movedSet A a \ U').card ∧
      iterStep A a t z ∈ U' ∧
      ∀ j < t, iterStep A a j z ∈ movedSet A a \ U' := by
  let hits : Set ℕ := {t : ℕ | 0 < t ∧ iterStep A a t z ∈ U'}
  have hzA : z ∈ movedSet A a := (Finset.mem_sdiff.mp hz).1
  have hzNotU : z ∉ U' := (Finset.mem_sdiff.mp hz).2
  rcases hInter with ⟨g, hg⟩
  rcases hCa.exists_lt_iterStep_eq hzA (Finset.mem_inter.mp hg).1 with ⟨t₀, ht₀Lt, hEqG⟩
  have hgU : g ∈ U' := (Finset.mem_inter.mp hg).2
  have ht₀Pos : 0 < t₀ := by
    by_contra hZero
    have h0 : t₀ = 0 := by omega
    rw [h0, iterStep_zero] at hEqG
    exact hzNotU (hEqG.symm ▸ hgU)
  have hHit₀ : iterStep A a t₀ z ∈ U' := by rwa [hEqG]
  have hNonempty : hits.Nonempty := ⟨t₀, ht₀Pos, hHit₀⟩
  let t := sInf hits
  rcases Nat.sInf_mem hNonempty with ⟨htPos, htHit⟩
  have htLeT₀ : t ≤ t₀ := Nat.sInf_le ⟨ht₀Pos, hHit₀⟩
  have htLtCard : t < (movedSet A a).card := lt_of_le_of_lt htLeT₀ ht₀Lt
  have hBefore : ∀ j < t, iterStep A a j z ∈ movedSet A a \ U' := by
    intro j hj
    refine Finset.mem_sdiff.mpr ⟨hCa.iterStep_mem_of_mem hzA j, ?_⟩
    by_cases hj0 : j = 0
    · subst hj0; simpa using hzNotU
    · intro hInU
      have hLe : t ≤ j := Nat.sInf_le ⟨by omega, hInU⟩
      omega
  have hInj : Set.InjOn (fun j => iterStep A a j z) ↑(Finset.range t) := by
    intro i hi j hj hEq
    exact hCa.injOn_iterStep hzA
      (lt_trans (Finset.mem_range.mp hi) htLtCard)
      (lt_trans (Finset.mem_range.mp hj) htLtCard) hEq
  have hSub : (Finset.range t).image (fun j => iterStep A a j z) ⊆ movedSet A a \ U' := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    exact hBefore j (Finset.mem_range.mp hj)
  have hCardLe : t ≤ (movedSet A a \ U').card := by
    have h1 := Finset.card_le_card hSub
    rw [Finset.card_image_of_injOn hInj, Finset.card_range] at h1
    exact h1
  exact ⟨t, htPos, hCardLe, htHit, hBefore⟩

/-- **Lemma 1 (`entry_pair_le_two_mul`)**: Given a non-cut-cycle `a ∈ S` with `S' = S.erase a`
and `U' = covered A S'`, every pair `{p, q} ⊆ covered A S` (`p ≠ q`) can be routed into `U'` by
an `S`-word of length at most `2 * |covered A S \ U'|`. -/
lemma entry_pair_le_two_mul [DecidableEq α] {S : Finset α} {a : α} (haS : a ∈ S)
    (hSingle : ∀ c ∈ S, IsSingleCycle A c)
    (hConn' : ∀ x ∈ covered A (S.erase a), ∀ y ∈ covered A (S.erase a), ReachOn A (S.erase a) x y)
    (hInter : (movedSet A a ∩ covered A (S.erase a)).Nonempty)
    (hOut : (covered A (S.erase a) \ movedSet A a).Nonempty)
    {p q : Q} (hp : p ∈ covered A S) (hq : q ∈ covered A S) (hpq : p ≠ q) :
    ∃ p' ∈ covered A (S.erase a), ∃ q' ∈ covered A (S.erase a),
      p' ≠ q' ∧ ∃ w : List α, WordIn (↑S : Set α) w ∧
        w.length ≤ 2 * (covered A S \ covered A (S.erase a)).card ∧
        A.image ({p, q} : Finset Q) w = {p', q'} := by
  have hCa : IsSingleCycle A a := hSingle a haS
  have hSingle' : ∀ c ∈ S.erase a, IsSingleCycle A c :=
    fun c hc => hSingle c (Finset.mem_of_mem_erase hc)
  have hCovUnion : covered A S = covered A (S.erase a) ∪ movedSet A a := by
    ext x
    simp only [mem_covered_iff, Finset.mem_union]
    constructor
    · rintro ⟨c, hcS, hx⟩
      by_cases hca : c = a
      · exact Or.inr (hca ▸ hx)
      · exact Or.inl ⟨c, Finset.mem_erase.mpr ⟨hca, hcS⟩, hx⟩
    · rintro (⟨c, hcS', hx⟩ | hxA)
      · exact ⟨c, Finset.mem_of_mem_erase hcS', hx⟩
      · exact ⟨a, haS, hxA⟩
  have hPaEq : covered A S \ covered A (S.erase a) = movedSet A a \ covered A (S.erase a) := by
    ext x
    simp only [hCovUnion, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hxU | hxA, hxNotU⟩
      · exact False.elim (hxNotU hxU)
      · exact ⟨hxA, hxNotU⟩
    · rintro ⟨hxA, hxNotU⟩
      exact ⟨Or.inr hxA, hxNotU⟩
  have hLa : (movedSet A a).card =
      (covered A S \ covered A (S.erase a)).card + (movedSet A a ∩ covered A (S.erase a)).card := by
    rw [hPaEq]
    exact (Finset.card_sdiff_add_card_inter (movedSet A a) (covered A (S.erase a))).symm
  have finish_word : ∀ (w : List α), WordIn (↑S : Set α) w →
      w.length ≤ 2 * (covered A S \ covered A (S.erase a)).card →
      A.eval p w ∈ covered A (S.erase a) → A.eval q w ∈ covered A (S.erase a) →
      ∃ p' ∈ covered A (S.erase a), ∃ q' ∈ covered A (S.erase a),
        p' ≠ q' ∧ ∃ w' : List α, WordIn (↑S : Set α) w' ∧
          w'.length ≤ 2 * (covered A S \ covered A (S.erase a)).card ∧
          A.image ({p, q} : Finset Q) w' = {p', q'} := by
    intro w hw hLen hpU hqU
    have hBij := bijective_eval_of_singleCycle (fun c hc => hSingle c (hw c hc))
    have hNe : A.eval p w ≠ A.eval q w := fun hEq => hpq (hBij.1 hEq)
    exact ⟨A.eval p w, hpU, A.eval q w, hqU, hNe, w, hw, hLen, image_pair_eq A p q w⟩
  by_cases hLargeK :
      (covered A S \ covered A (S.erase a)).card + 1 ≤
        (movedSet A a ∩ covered A (S.erase a)).card
  · -- Case 1: pigeonhole over `t ∈ range (2 * d + 1)`
    let d := (covered A S \ covered A (S.erase a)).card
    let T := Finset.range (2 * d + 1)
    let bad : Q → Finset ℕ :=
      fun x => T.filter (fun t => iterStep A a t x ∈ covered A S \ covered A (S.erase a))
    have card_bad_le : ∀ x ∈ covered A S, (bad x).card ≤ d := by
      intro x hxCov
      by_cases hxA : x ∈ movedSet A a
      · have hInj : Set.InjOn (fun t => iterStep A a t x) ↑(bad x) := by
          intro t₁ ht₁ t₂ ht₂ hEq
          have h1 : t₁ < (movedSet A a).card := by
            have := Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1
            dsimp [d] at *; omega
          have h2 : t₂ < (movedSet A a).card := by
            have := Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1
            dsimp [d] at *; omega
          exact hCa.injOn_iterStep hxA h1 h2 hEq
        have hSub : (bad x).image (fun t => iterStep A a t x) ⊆
            covered A S \ covered A (S.erase a) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
          exact (Finset.mem_filter.mp ht).2
        have hCard := Finset.card_le_card hSub
        rwa [Finset.card_image_of_injOn hInj] at hCard
      · have hxU' : x ∈ covered A (S.erase a) := by
          rw [hCovUnion] at hxCov
          exact (Finset.mem_union.mp hxCov).resolve_right hxA
        have hEmpty : bad x = ∅ := by
          ext t
          simp only [bad, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _
          rw [iterStep_eq_self_of_not_mem_movedSet A hxA t]
          exact fun hInPa => (Finset.mem_sdiff.mp hInPa).2 hxU'
        rw [hEmpty]; simp
    have hUnionCard : (bad p ∪ bad q).card < T.card := by
      have h1 := Finset.card_union_le (bad p) (bad q)
      have h2 := card_bad_le p hp
      have h3 := card_bad_le q hq
      have hT : T.card = 2 * d + 1 := Finset.card_range _
      omega
    have hSubT : bad p ∪ bad q ⊂ T := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.union_subset (Finset.filter_subset _ T) (Finset.filter_subset _ T), ?_⟩
      intro hEq
      exact hUnionCard.ne (congrArg Finset.card hEq)
    rcases Finset.exists_of_ssubset hSubT with ⟨t, htT, htNotBad⟩
    have htLe : t ≤ 2 * (covered A S \ covered A (S.erase a)).card := by
      have := Finset.mem_range.mp htT; dsimp [d] at *; omega
    have hNotP : iterStep A a t p ∉ covered A S \ covered A (S.erase a) := fun hIn =>
      htNotBad (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htT, hIn⟩))
    have hNotQ : iterStep A a t q ∉ covered A S \ covered A (S.erase a) := fun hIn =>
      htNotBad (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htT, hIn⟩))
    have hInCovP : iterStep A a t p ∈ covered A S := by
      rw [← eval_replicate]
      exact eval_mem_covered hSingle hp (wordIn_replicate haS t)
    have hInCovQ : iterStep A a t q ∈ covered A S := by
      rw [← eval_replicate]
      exact eval_mem_covered hSingle hq (wordIn_replicate haS t)
    have hpU : A.eval p (List.replicate t a) ∈ covered A (S.erase a) := by
      rw [eval_replicate]
      by_contra hNotU
      exact hNotP (Finset.mem_sdiff.mpr ⟨hInCovP, hNotU⟩)
    have hqU : A.eval q (List.replicate t a) ∈ covered A (S.erase a) := by
      rw [eval_replicate]
      by_contra hNotU
      exact hNotQ (Finset.mem_sdiff.mpr ⟨hInCovQ, hNotU⟩)
    exact finish_word (List.replicate t a) (wordIn_replicate haS t)
      (by simp [htLe]) hpU hqU
  · -- Case 2: `k' ≤ d`
    have hkLeD :
        (movedSet A a ∩ covered A (S.erase a)).card ≤
          (covered A S \ covered A (S.erase a)).card := by omega
    have hdEq :
        (movedSet A a \ covered A (S.erase a)).card =
          (covered A S \ covered A (S.erase a)).card := by rw [hPaEq]
    have one_in_one_out : ∀ {u z : Q},
        u ∈ covered A (S.erase a) → z ∈ covered A S \ covered A (S.erase a) →
        ∃ w : List α, WordIn (↑S : Set α) w ∧
          w.length ≤ 2 * (covered A S \ covered A (S.erase a)).card ∧
          A.eval u w ∈ covered A (S.erase a) ∧ A.eval z w ∈ covered A (S.erase a) := by
      intro u z huU hzPa
      rcases exists_park_out_of_cycle hSingle' hConn' hOut huU with ⟨wp, hwpIn, hwpLen, hwpDst⟩
      have hzMoved : z ∈ movedSet A a \ covered A (S.erase a) := hPaEq ▸ hzPa
      rcases exists_first_hit_le hCa hInter hzMoved with ⟨t₁, _, ht₁Le, ht₁Hit, _⟩
      rw [hdEq] at ht₁Le
      let w := wp ++ List.replicate t₁ a
      have hwIn : WordIn (↑S : Set α) w :=
        wordIn_append (fun c hc => Finset.mem_of_mem_erase (hwpIn c hc)) (wordIn_replicate haS t₁)
      refine ⟨w, hwIn,
        by simp only [w, List.length_append, List.length_replicate]; omega, ?_, ?_⟩
      · dsimp [w]
        rw [Automaton.eval_append, eval_replicate,
          iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hwpDst).2 t₁]
        exact (Finset.mem_sdiff.mp hwpDst).1
      · dsimp [w]
        have hzNotU : z ∉ covered A (S.erase a) := (Finset.mem_sdiff.mp hzPa).2
        rw [Automaton.eval_append, eval_eq_self_of_not_mem_covered hzNotU hwpIn, eval_replicate]
        exact ht₁Hit
    by_cases hpU : p ∈ covered A (S.erase a)
    · by_cases hqU : q ∈ covered A (S.erase a)
      · exact finish_word [] (wordIn_nil _) (by simp) hpU hqU
      · have hqPa : q ∈ covered A S \ covered A (S.erase a) := Finset.mem_sdiff.mpr ⟨hq, hqU⟩
        rcases one_in_one_out hpU hqPa with ⟨w, hwIn, hLen, hpU', hqU'⟩
        exact finish_word w hwIn hLen hpU' hqU'
    · by_cases hqU : q ∈ covered A (S.erase a)
      · have hpPa : p ∈ covered A S \ covered A (S.erase a) := Finset.mem_sdiff.mpr ⟨hp, hpU⟩
        rcases one_in_one_out hqU hpPa with ⟨w, hwIn, hLen, hqU', hpU'⟩
        exact finish_word w hwIn hLen hpU' hqU'
      · have hpMoved : p ∈ movedSet A a \ covered A (S.erase a) :=
          hPaEq ▸ Finset.mem_sdiff.mpr ⟨hp, hpU⟩
        have hqMoved : q ∈ movedSet A a \ covered A (S.erase a) :=
          hPaEq ▸ Finset.mem_sdiff.mpr ⟨hq, hqU⟩
        rcases exists_first_hit_le hCa hInter hpMoved with ⟨tp, _, htpLe, htpHit, htpBefore⟩
        rcases exists_first_hit_le hCa hInter hqMoved with ⟨tq, _, htqLe, htqHit, htqBefore⟩
        rw [hdEq] at htpLe htqLe
        have both_aux : ∀ {x y : Q} {tx ty : ℕ},
            ty ≤ tx → tx ≤ (covered A S \ covered A (S.erase a)).card →
            iterStep A a tx x ∈ covered A (S.erase a) →
            (∀ j < tx, iterStep A a j x ∈ movedSet A a \ covered A (S.erase a)) →
            iterStep A a ty y ∈ covered A (S.erase a) →
            ∃ w : List α, WordIn (↑S : Set α) w ∧
              w.length ≤ 2 * (covered A S \ covered A (S.erase a)).card ∧
              A.eval x w ∈ covered A (S.erase a) ∧ A.eval y w ∈ covered A (S.erase a) := by
          intro x y tx ty hLe htxLe hxHit hxBefore hyHit
          rcases eq_or_lt_of_le hLe with rfl | hLt
          · refine ⟨List.replicate ty a, wordIn_replicate haS ty, by simp; omega, ?_, ?_⟩
            · rwa [eval_replicate]
            · rwa [eval_replicate]
          · have hxMid : iterStep A a ty x ∈ movedSet A a \ covered A (S.erase a) :=
              hxBefore ty hLt
            rcases exists_park_out_of_cycle hSingle' hConn' hOut hyHit
              with ⟨wp, hwpIn, hwpLen, hwpDst⟩
            let w := List.replicate ty a ++ wp ++ List.replicate (tx - ty) a
            have hwIn : WordIn (↑S : Set α) w :=
              wordIn_append
                (wordIn_append (wordIn_replicate haS ty)
                  (fun c hc => Finset.mem_of_mem_erase (hwpIn c hc)))
                (wordIn_replicate haS (tx - ty))
            refine ⟨w, hwIn, ?_, ?_, ?_⟩
            · simp only [w, List.length_append, List.length_replicate]; omega
            · dsimp [w]
              rw [Automaton.eval_append, Automaton.eval_append, eval_replicate A a ty x,
                eval_eq_self_of_not_mem_covered (Finset.mem_sdiff.mp hxMid).2 hwpIn,
                eval_replicate, ← iterStep_add]
              have hAdd : tx - ty + ty = tx := by omega
              rw [hAdd]; exact hxHit
            · dsimp [w]
              rw [Automaton.eval_append, Automaton.eval_append, eval_replicate A a ty y,
                eval_replicate,
                iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hwpDst).2 (tx - ty)]
              exact (Finset.mem_sdiff.mp hwpDst).1
        rcases le_total tq tp with hLe | hGe
        · rcases both_aux hLe htpLe htpHit htpBefore htqHit with ⟨w, hwIn, hLen, hpU', hqU'⟩
          exact finish_word w hwIn hLen hpU' hqU'
        · rcases both_aux hGe htqLe htqHit htqBefore htpHit with ⟨w, hwIn, hLen, hqU', hpU'⟩
          exact finish_word w hwIn hLen hpU' hqU'

/-- **Inverse Lemma 1 (`exit_pair_le_two_mul`)**: By permutation-inversion duality on `S`, for
every target pair `{r, s} ⊆ covered A S` (`r ≠ s`), some pair `{u*, v*} ⊆ covered A (S.erase a)`
(`u* ≠ v*`) reaches `{r, s}` in at most `2 * |covered A S \ covered A (S.erase a)|` forward steps. -/
lemma exit_pair_le_two_mul [DecidableEq α] {S : Finset α} (H : IsIrredundantConnected A S)
    {a : α} (haS : a ∈ S)
    (hConn' : ∀ x ∈ covered A (S.erase a), ∀ y ∈ covered A (S.erase a), ReachOn A (S.erase a) x y)
    (hInter : (movedSet A a ∩ covered A (S.erase a)).Nonempty)
    (hOut : (covered A (S.erase a) \ movedSet A a).Nonempty)
    {r s : Q} (hr : r ∈ covered A S) (hs : s ∈ covered A S) (hrs : r ≠ s) :
    ∃ u ∈ covered A (S.erase a), ∃ v ∈ covered A (S.erase a),
      u ≠ v ∧ ∃ w : List α, WordIn (↑S : Set α) w ∧
        w.length ≤ 2 * (covered A S \ covered A (S.erase a)).card ∧
        A.image ({u, v} : Finset Q) w = {r, s} := by
  have hInv := H.toInv
  have hSingle' : ∀ c ∈ S.erase a, IsSingleCycle A c :=
    fun c hc => H.single c (Finset.mem_of_mem_erase hc)
  have hCovS : covered (invAutomaton A) S = covered A S := covered_invAutomaton H.single
  have hCovS' : covered (invAutomaton A) (S.erase a) = covered A (S.erase a) :=
    covered_invAutomaton hSingle'
  have hMovedA : movedSet (invAutomaton A) a = movedSet A a :=
    movedSet_invAutomaton (H.single a haS)
  have hConnInv' : ∀ x ∈ covered (invAutomaton A) (S.erase a),
      ∀ y ∈ covered (invAutomaton A) (S.erase a), ReachOn (invAutomaton A) (S.erase a) x y := by
    intro x hx y hy
    rw [hCovS'] at hx hy
    exact (reachOn_invAutomaton_iff hSingle').mpr (hConn' y hy x hx)
  have hInterInv : (movedSet (invAutomaton A) a ∩ covered (invAutomaton A) (S.erase a)).Nonempty := by
    simpa [hMovedA, hCovS'] using hInter
  have hOutInv : (covered (invAutomaton A) (S.erase a) \ movedSet (invAutomaton A) a).Nonempty := by
    simpa [hMovedA, hCovS'] using hOut
  rcases entry_pair_le_two_mul (A := invAutomaton A) haS hInv.single hConnInv' hInterInv hOutInv
      (hCovS.symm ▸ hr) (hCovS.symm ▸ hs) hrs
    with ⟨u, hu, v, hv, huv, w, hwIn, hLen, hImgInv⟩
  rw [hCovS'] at hu hv
  rw [hCovS, hCovS'] at hLen
  have hSingleW : ∀ c ∈ w, IsSingleCycle A c := fun c hc => H.single c (hwIn c hc)
  refine ⟨u, hu, v, hv, huv, w.reverse, wordIn_reverse hwIn, by simpa using hLen, ?_⟩
  rw [← hImgInv, image_invAutomaton_reverse ({r, s} : Finset Q) hSingleW]

/-- Leaf-peeling induction on `S.card`: any irredundant connected proper coinciding-cycle family
`S` routes every pair in `covered A S` to every pair in `covered A S` in at most
`4 * (covered A S).card - 9` letters. -/
theorem IsIrredundantConnected.pair_routing [DecidableEq α] :
    ∀ {m : ℕ} {S : Finset α}, S.card = m → S.Nonempty → IsIrredundantConnected A S →
      ∀ {p q r s : Q},
        p ∈ covered A S → q ∈ covered A S → p ≠ q →
        r ∈ covered A S → s ∈ covered A S → r ≠ s →
        ∃ w : List α, WordIn (↑S : Set α) w ∧
          w.length ≤ 4 * (covered A S).card - 9 ∧
          A.image ({p, q} : Finset Q) w = {r, s} := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro S hCardEq hNonempty H p q r s hp hq hpq hr hs hrs
      have hTwoLe : 2 ≤ m := hCardEq ▸ H.two_le_card hNonempty
      by_cases hBase : m = 2
      · -- Base case: `S.card = 2`
        have hCard2 : S.card = 2 := hCardEq.trans hBase
        rcases Finset.card_eq_two.mp hCard2 with ⟨a, b, hab, rfl⟩
        have haS : a ∈ ({a, b} : Finset α) := by simp
        have hbS : b ∈ ({a, b} : Finset α) := by simp
        have hCovPair : covered A {a, b} = movedSet A a ∪ movedSet A b := by
          ext x; simp [covered]
        have hDiffA : (movedSet A a \ movedSet A b).Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmpty
          have hEq : covered A {a, b} = movedSet A b := by
            rw [hCovPair, Finset.union_eq_right.mpr hEmpty]
          have hLt := H.proper b hbS
          rw [hEq] at hLt
          exact Nat.lt_irrefl _ hLt
        have hDiffB : (movedSet A b \ movedSet A a).Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmpty
          have hEq : covered A {a, b} = movedSet A a := by
            rw [hCovPair, Finset.union_eq_left.mpr hEmpty]
          have hLt := H.proper a haS
          rw [hEq] at hLt
          exact Nat.lt_irrefl _ hLt
        have hInterPos : 0 < (movedSet A a ∩ movedSet A b).card := by
          rcases Finset.card_pos.mp (H.single a haS).card_pos with ⟨xa, hxa⟩
          rcases Finset.card_pos.mp (H.single b hbS).card_pos with ⟨yb, hyb⟩
          have hReach := H.conn xa (by rw [hCovPair]; exact Finset.mem_union_left _ hxa)
            yb (by rw [hCovPair]; exact Finset.mem_union_right _ hyb)
          rcases isChain_of_reachOn H.single haS hbS hxa hyb hReach with ⟨L, hChain⟩
          rcases hChain.exists_ne_inter hab with ⟨c, hcMem, hcNeB, hInt⟩
          have hcEqA : c = a := by
            rcases Finset.mem_insert.mp hcMem with rfl | hcSingle
            · rfl
            · exact False.elim (hcNeB (Finset.mem_singleton.mp hcSingle))
          subst hcEqA
          exact Finset.card_pos.mpr (by simpa [Finset.inter_comm] using hInt)
        rcases H.coincide a haS b hbS hInterPos with ⟨⟨qa, hqa, hArcA⟩, ⟨qb, hqb, hArcB⟩⟩
        let setup : TwoCycleSetup A a b :=
          ⟨H.single a haS, H.single b hbS, qa, hqa, hArcA, qb, hqb, hArcB, hDiffA, hDiffB⟩
        rw [hCovPair] at hp hq hr hs ⊢
        rcases setup.pair_routing hp hq hpq hr hs hrs with ⟨w, hw, hLen, hImg⟩
        refine ⟨w, ?_, hLen, hImg⟩
        intro c hc
        have hcSet : c ∈ ({a, b} : Set α) := hw c hc
        simpa using hcSet
      · -- Inductive step: `3 ≤ S.card`
        have hThreeLe : 3 ≤ S.card := by omega
        rcases H.peel hThreeLe with ⟨a, haS, H', hInter, _, hOut⟩
        have hCardS' : (S.erase a).card = m - 1 := by
          rw [Finset.card_erase_of_mem haS]; omega
        have hNonemptyS' : (S.erase a).Nonempty := by
          apply Finset.card_pos.mp; omega
        rcases entry_pair_le_two_mul haS H.single H'.conn hInter hOut hp hq hpq
          with ⟨p', hp', q', hq', hpq', w₁, hw₁, hLen₁, hImg₁⟩
        rcases exit_pair_le_two_mul H haS H'.conn hInter hOut hr hs hrs
          with ⟨u, hu, v, hv, huv, w₃, hw₃, hLen₃, hImg₃⟩
        rcases ih (m - 1) (by omega) hCardS' hNonemptyS' H' hp' hq' hpq' hu hv huv
          with ⟨w₂, hw₂, hLen₂, hImg₂⟩
        have hw₂S : WordIn (↑S : Set α) w₂ :=
          fun c hc => Finset.mem_of_mem_erase (hw₂ c hc)
        have hSubCov : covered A (S.erase a) ⊆ covered A S := by
          intro x hx
          rcases mem_covered_iff.mp hx with ⟨c, hc, hxC⟩
          exact mem_covered_iff.mpr ⟨c, Finset.mem_of_mem_erase hc, hxC⟩
        have hCardSplit :
            (covered A S \ covered A (S.erase a)).card + (covered A (S.erase a)).card =
              (covered A S).card := by
          have hInterEq : covered A S ∩ covered A (S.erase a) = covered A (S.erase a) :=
            Finset.inter_eq_right.mpr hSubCov
          have h := Finset.card_sdiff_add_card_inter (covered A S) (covered A (S.erase a))
          rwa [hInterEq] at h
        have hThreeU' : 3 ≤ (covered A (S.erase a)).card := H'.three_le_covered hNonemptyS'
        refine ⟨w₁ ++ w₂ ++ w₃, wordIn_append (wordIn_append hw₁ hw₂S) hw₃, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [Automaton.image_append, Automaton.image_append, hImg₁, hImg₂, hImg₃]

/-- **Two-Leaf Duality Reduction (`|S| ≥ 3 → |S| = 2` at `2 M - 3`)**:
If every two-cycle gadget `TwoCycleSetup A a b` routes unordered pairs in at most
`2 * |S_a ∪ S_b| - 3` letters, then every irredundant connected proper coinciding-cycle family `S`
routes every unordered pair in `covered A S` to every unordered pair in `covered A S` in at most
`2 * (covered A S).card - 3` letters. -/
theorem IsIrredundantConnected.pair_routing_of_twoCycleBound [DecidableEq α]
    (hTwoCycle : ∀ {a b : α}, TwoCycleSetup A a b → ∀ {p q r s : Q},
      p ∈ movedSet A a ∪ movedSet A b → q ∈ movedSet A a ∪ movedSet A b → p ≠ q →
      r ∈ movedSet A a ∪ movedSet A b → s ∈ movedSet A a ∪ movedSet A b → r ≠ s →
      ∃ w : List α, WordIn ({a, b} : Set α) w ∧
        w.length ≤ 2 * (movedSet A a ∪ movedSet A b).card - 3 ∧
        A.image ({p, q} : Finset Q) w = {r, s}) :
    ∀ {m : ℕ} {S : Finset α}, S.card = m → S.Nonempty → IsIrredundantConnected A S →
      ∀ {p q r s : Q},
        p ∈ covered A S → q ∈ covered A S → p ≠ q →
        r ∈ covered A S → s ∈ covered A S → r ≠ s →
        ∃ w : List α, WordIn (↑S : Set α) w ∧
          w.length ≤ 2 * (covered A S).card - 3 ∧
          A.image ({p, q} : Finset Q) w = {r, s} := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro S hCardEq hNonempty H p q r s hp hq hpq hr hs hrs
      have hTwoLe : 2 ≤ m := hCardEq ▸ H.two_le_card hNonempty
      by_cases hBase : m = 2
      · have hCard2 : S.card = 2 := hCardEq.trans hBase
        rcases Finset.card_eq_two.mp hCard2 with ⟨a, b, hab, rfl⟩
        have haS : a ∈ ({a, b} : Finset α) := by simp
        have hbS : b ∈ ({a, b} : Finset α) := by simp
        have hCovPair : covered A {a, b} = movedSet A a ∪ movedSet A b := by
          ext x; simp [covered]
        have hDiffA : (movedSet A a \ movedSet A b).Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmpty
          have hEq : covered A {a, b} = movedSet A b := by
            rw [hCovPair, Finset.union_eq_right.mpr hEmpty]
          have hLt := H.proper b hbS
          rw [hEq] at hLt
          exact Nat.lt_irrefl _ hLt
        have hDiffB : (movedSet A b \ movedSet A a).Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmpty
          have hEq : covered A {a, b} = movedSet A a := by
            rw [hCovPair, Finset.union_eq_left.mpr hEmpty]
          have hLt := H.proper a haS
          rw [hEq] at hLt
          exact Nat.lt_irrefl _ hLt
        have hInterPos : 0 < (movedSet A a ∩ movedSet A b).card := by
          rcases Finset.card_pos.mp (H.single a haS).card_pos with ⟨xa, hxa⟩
          rcases Finset.card_pos.mp (H.single b hbS).card_pos with ⟨yb, hyb⟩
          have hReach := H.conn xa (by rw [hCovPair]; exact Finset.mem_union_left _ hxa)
            yb (by rw [hCovPair]; exact Finset.mem_union_right _ hyb)
          rcases isChain_of_reachOn H.single haS hbS hxa hyb hReach with ⟨L, hChain⟩
          rcases hChain.exists_ne_inter hab with ⟨c, hcMem, hcNeB, hInt⟩
          have hcEqA : c = a := by
            rcases Finset.mem_insert.mp hcMem with rfl | hcSingle
            · rfl
            · exact False.elim (hcNeB (Finset.mem_singleton.mp hcSingle))
          subst hcEqA
          exact Finset.card_pos.mpr (by simpa [Finset.inter_comm] using hInt)
        rcases H.coincide a haS b hbS hInterPos with ⟨⟨qa, hqa, hArcA⟩, ⟨qb, hqb, hArcB⟩⟩
        let setup : TwoCycleSetup A a b :=
          ⟨H.single a haS, H.single b hbS, qa, hqa, hArcA, qb, hqb, hArcB, hDiffA, hDiffB⟩
        rw [hCovPair] at hp hq hr hs ⊢
        rcases hTwoCycle setup hp hq hpq hr hs hrs with ⟨w, hw, hLen, hImg⟩
        refine ⟨w, ?_, hLen, hImg⟩
        intro c hc
        have hcSet : c ∈ ({a, b} : Set α) := hw c hc
        simpa using hcSet
      · have hThreeLe : 3 ≤ S.card := by omega
        have hThreeCov : 3 ≤ (covered A S).card := H.three_le_covered hNonempty
        have peel_target : ∀ {c : α}, c ∈ S →
            IsIrredundantConnected A (S.erase c) →
            (movedSet A c ∩ covered A (S.erase c)).Nonempty →
            (covered A (S.erase c) \ movedSet A c).Nonempty →
            r ∈ covered A (S.erase c) → s ∈ covered A (S.erase c) →
            ∃ w : List α, WordIn (↑S : Set α) w ∧
              w.length ≤ 2 * (covered A S).card - 3 ∧
              A.image ({p, q} : Finset Q) w = {r, s} := by
          intro c hcS H' hInter hOut hrU hsU
          have hCardS' : (S.erase c).card = m - 1 := by
            rw [Finset.card_erase_of_mem hcS]; omega
          have hNonemptyS' : (S.erase c).Nonempty := Finset.card_pos.mp (by omega)
          rcases entry_pair_le_two_mul hcS H.single H'.conn hInter hOut hp hq hpq
            with ⟨p', hp', q', hq', hpq', w₁, hw₁, hLen₁, hImg₁⟩
          rcases ih (m - 1) (by omega) hCardS' hNonemptyS' H' hp' hq' hpq' hrU hsU hrs
            with ⟨w₂, hw₂, hLen₂, hImg₂⟩
          have hw₂S : WordIn (↑S : Set α) w₂ :=
            fun d hd => Finset.mem_of_mem_erase (hw₂ d hd)
          have hSubCov : covered A (S.erase c) ⊆ covered A S := by
            intro x hx
            rcases mem_covered_iff.mp hx with ⟨d, hd, hxD⟩
            exact mem_covered_iff.mpr ⟨d, Finset.mem_of_mem_erase hd, hxD⟩
          have hCardSplit :
              (covered A S \ covered A (S.erase c)).card + (covered A (S.erase c)).card =
                (covered A S).card := by
            have hInterEq : covered A S ∩ covered A (S.erase c) = covered A (S.erase c) :=
              Finset.inter_eq_right.mpr hSubCov
            have h := Finset.card_sdiff_add_card_inter (covered A S) (covered A (S.erase c))
            rwa [hInterEq] at h
          have hThreeU' : 3 ≤ (covered A (S.erase c)).card := H'.three_le_covered hNonemptyS'
          refine ⟨w₁ ++ w₂, wordIn_append hw₁ hw₂S, ?_, ?_⟩
          · simp only [List.length_append]; omega
          · rw [Automaton.image_append, hImg₁, hImg₂]
        have peel_source : ∀ {c : α}, c ∈ S →
            IsIrredundantConnected A (S.erase c) →
            (movedSet A c ∩ covered A (S.erase c)).Nonempty →
            (covered A (S.erase c) \ movedSet A c).Nonempty →
            p ∈ covered A (S.erase c) → q ∈ covered A (S.erase c) →
            ∃ w : List α, WordIn (↑S : Set α) w ∧
              w.length ≤ 2 * (covered A S).card - 3 ∧
              A.image ({p, q} : Finset Q) w = {r, s} := by
          intro c hcS H' hInter hOut hpU hqU
          have hCardS' : (S.erase c).card = m - 1 := by
            rw [Finset.card_erase_of_mem hcS]; omega
          have hNonemptyS' : (S.erase c).Nonempty := Finset.card_pos.mp (by omega)
          rcases exit_pair_le_two_mul H hcS H'.conn hInter hOut hr hs hrs
            with ⟨u, hu, v, hv, huv, w₃, hw₃, hLen₃, hImg₃⟩
          rcases ih (m - 1) (by omega) hCardS' hNonemptyS' H' hpU hqU hpq hu hv huv
            with ⟨w₂, hw₂, hLen₂, hImg₂⟩
          have hw₂S : WordIn (↑S : Set α) w₂ :=
            fun d hd => Finset.mem_of_mem_erase (hw₂ d hd)
          have hSubCov : covered A (S.erase c) ⊆ covered A S := by
            intro x hx
            rcases mem_covered_iff.mp hx with ⟨d, hd, hxD⟩
            exact mem_covered_iff.mpr ⟨d, Finset.mem_of_mem_erase hd, hxD⟩
          have hCardSplit :
              (covered A S \ covered A (S.erase c)).card + (covered A (S.erase c)).card =
                (covered A S).card := by
            have hInterEq : covered A S ∩ covered A (S.erase c) = covered A (S.erase c) :=
              Finset.inter_eq_right.mpr hSubCov
            have h := Finset.card_sdiff_add_card_inter (covered A S) (covered A (S.erase c))
            rwa [hInterEq] at h
          have hThreeU' : 3 ≤ (covered A (S.erase c)).card := H'.three_le_covered hNonemptyS'
          refine ⟨w₂ ++ w₃, wordIn_append hw₂S hw₃, ?_, ?_⟩
          · simp only [List.length_append]; omega
          · rw [Automaton.image_append, hImg₂, hImg₃]
        rcases H.peel hThreeLe with ⟨c₁, hc₁S, H₁, hInter₁, hSdiff₁, hOut₁⟩
        rcases H.peel_ne hThreeLe hc₁S with ⟨c₂, hc₂S, hc₂Ne, H₂, hInter₂, _, hOut₂⟩
        by_cases hT₁ : r ∈ covered A (S.erase c₁) ∧ s ∈ covered A (S.erase c₁)
        · exact peel_target hc₁S H₁ hInter₁ hOut₁ hT₁.1 hT₁.2
        · by_cases hT₂ : r ∈ covered A (S.erase c₂) ∧ s ∈ covered A (S.erase c₂)
          · exact peel_target hc₂S H₂ hInter₂ hOut₂ hT₂.1 hT₂.2
          · by_cases hS₁ : p ∈ covered A (S.erase c₁) ∧ q ∈ covered A (S.erase c₁)
            · exact peel_source hc₁S H₁ hInter₁ hOut₁ hS₁.1 hS₁.2
            · by_cases hS₂ : p ∈ covered A (S.erase c₂) ∧ q ∈ covered A (S.erase c₂)
              · exact peel_source hc₂S H₂ hInter₂ hOut₂ hS₂.1 hS₂.2
              · have mem_moved_of_not_erase : ∀ {c : α} {x : Q},
                    x ∈ covered A S → x ∉ covered A (S.erase c) → x ∈ movedSet A c := by
                  intro c x hxCov hxNot
                  rcases mem_covered_iff.mp hxCov with ⟨d, hdS, hxD⟩
                  by_cases hdc : d = c
                  · exact hdc ▸ hxD
                  · exact False.elim (hxNot (mem_covered_iff.mpr
                      ⟨d, Finset.mem_erase.mpr ⟨hdc, hdS⟩, hxD⟩))
                have mem_erase_of_not_other : ∀ {x : Q},
                    x ∈ covered A S → x ∉ covered A (S.erase c₂) →
                    x ∈ covered A (S.erase c₁) ∧ x ∉ movedSet A c₁ := by
                  intro x hxCov hxNot₂
                  have hxC₂ : x ∈ movedSet A c₂ := mem_moved_of_not_erase hxCov hxNot₂
                  have hxU₁ : x ∈ covered A (S.erase c₁) :=
                    mem_covered_iff.mpr ⟨c₂, Finset.mem_erase.mpr ⟨hc₂Ne, hc₂S⟩, hxC₂⟩
                  have hxNotC₁ : x ∉ movedSet A c₁ := fun hxC₁ =>
                    hxNot₂ (mem_covered_iff.mpr
                      ⟨c₁, Finset.mem_erase.mpr ⟨hc₂Ne.symm, hc₁S⟩, hxC₁⟩)
                  exact ⟨hxU₁, hxNotC₁⟩
                have route_private : ∀ {x₁ x₂ y₁ y₂ : Q},
                    x₁ ∈ covered A S → x₁ ∉ covered A (S.erase c₁) →
                    x₂ ∈ covered A S → x₂ ∉ covered A (S.erase c₂) →
                    y₁ ∈ covered A S → y₁ ∉ covered A (S.erase c₁) →
                    y₂ ∈ covered A S → y₂ ∉ covered A (S.erase c₂) →
                    ∃ w : List α, WordIn (↑S : Set α) w ∧
                      w.length ≤ 2 * (covered A S).card - 3 ∧
                      A.image ({x₁, x₂} : Finset Q) w = {y₁, y₂} := by
                  intro x₁ x₂ y₁ y₂ hx₁Cov hx₁Not hx₂Cov hx₂Not hy₁Cov hy₁Not hy₂Cov hy₂Not
                  have hx₁C₁ : x₁ ∈ movedSet A c₁ := mem_moved_of_not_erase hx₁Cov hx₁Not
                  have hy₁C₁ : y₁ ∈ movedSet A c₁ := mem_moved_of_not_erase hy₁Cov hy₁Not
                  have ⟨hx₂U₁, hx₂NotC₁⟩ := mem_erase_of_not_other hx₂Cov hx₂Not
                  have ⟨hy₂U₁, _⟩ := mem_erase_of_not_other hy₂Cov hy₂Not
                  rcases (H.single c₁ hc₁S).exists_lt_iterStep_eq hx₁C₁ hy₁C₁ with ⟨t, htLt, hIter⟩
                  rcases exists_shortest_reachOn_le H₁.single H₁.conn hx₂U₁ hy₂U₁
                    with ⟨w₂, hw₂In, hw₂Len, hw₂Eval⟩
                  let w₁ := List.replicate t c₁
                  have hw₁In : WordIn (↑S : Set α) w₁ := wordIn_replicate hc₁S t
                  have hw₂S : WordIn (↑S : Set α) w₂ :=
                    fun d hd => Finset.mem_of_mem_erase (hw₂In d hd)
                  have hEval₁ : A.eval x₁ (w₁ ++ w₂) = y₁ := by
                    rw [Automaton.eval_append, eval_replicate, hIter,
                      eval_eq_self_of_not_mem_covered hy₁Not hw₂In]
                  have hEval₂ : A.eval x₂ (w₁ ++ w₂) = y₂ := by
                    rw [Automaton.eval_append, eval_replicate,
                      iterStep_eq_self_of_not_mem_movedSet A hx₂NotC₁ t, hw₂Eval]
                  have hProperC₁ : (movedSet A c₁).card < (covered A S).card :=
                    H.proper c₁ hc₁S
                  have hSubCov₁ : covered A (S.erase c₁) ⊆ covered A S := by
                    intro z hz
                    rcases mem_covered_iff.mp hz with ⟨d, hd, hzD⟩
                    exact mem_covered_iff.mpr ⟨d, Finset.mem_of_mem_erase hd, hzD⟩
                  have hCardSplit₁ :
                      (covered A S \ covered A (S.erase c₁)).card +
                        (covered A (S.erase c₁)).card = (covered A S).card := by
                    have hInterEq : covered A S ∩ covered A (S.erase c₁) =
                        covered A (S.erase c₁) := Finset.inter_eq_right.mpr hSubCov₁
                    have h := Finset.card_sdiff_add_card_inter (covered A S)
                      (covered A (S.erase c₁))
                    rwa [hInterEq] at h
                  have hPosSdiff₁ : 1 ≤ (covered A S \ covered A (S.erase c₁)).card :=
                    Finset.card_pos.mpr hSdiff₁
                  refine ⟨w₁ ++ w₂, wordIn_append hw₁In hw₂S, ?_, ?_⟩
                  · simp only [w₁, List.length_append, List.length_replicate]; omega
                  · rw [image_pair_eq, hEval₁, hEval₂]
                have split_pair : ∀ {u v : Q},
                    u ∈ covered A S → v ∈ covered A S →
                    ¬ (u ∈ covered A (S.erase c₁) ∧ v ∈ covered A (S.erase c₁)) →
                    ¬ (u ∈ covered A (S.erase c₂) ∧ v ∈ covered A (S.erase c₂)) →
                    (u ∉ covered A (S.erase c₁) ∧ v ∉ covered A (S.erase c₂)) ∨
                    (v ∉ covered A (S.erase c₁) ∧ u ∉ covered A (S.erase c₂)) := by
                  intro u v huCov hvCov hNot₁ hNot₂
                  by_cases hu₁ : u ∈ covered A (S.erase c₁)
                  · have hvNot₁ : v ∉ covered A (S.erase c₁) := fun hv₁ => hNot₁ ⟨hu₁, hv₁⟩
                    have hv₂ : v ∈ covered A (S.erase c₂) :=
                      mem_covered_iff.mpr ⟨c₁, Finset.mem_erase.mpr ⟨hc₂Ne.symm, hc₁S⟩,
                        mem_moved_of_not_erase hvCov hvNot₁⟩
                    have huNot₂ : u ∉ covered A (S.erase c₂) := fun hu₂ => hNot₂ ⟨hu₂, hv₂⟩
                    exact Or.inr ⟨hvNot₁, huNot₂⟩
                  · have hu₂ : u ∈ covered A (S.erase c₂) :=
                      mem_covered_iff.mpr ⟨c₁, Finset.mem_erase.mpr ⟨hc₂Ne.symm, hc₁S⟩,
                        mem_moved_of_not_erase huCov hu₁⟩
                    have hvNot₂ : v ∉ covered A (S.erase c₂) := fun hv₂ => hNot₂ ⟨hu₂, hv₂⟩
                    exact Or.inl ⟨hu₁, hvNot₂⟩
                rcases split_pair hp hq hS₁ hS₂ with ⟨hpNot₁, hqNot₂⟩ | ⟨hqNot₁, hpNot₂⟩ <;>
                  rcases split_pair hr hs hT₁ hT₂ with ⟨hrNot₁, hsNot₂⟩ | ⟨hsNot₁, hrNot₂⟩
                · exact route_private hp hpNot₁ hq hqNot₂ hr hrNot₁ hs hsNot₂
                · rcases route_private hp hpNot₁ hq hqNot₂ hs hsNot₁ hr hrNot₂
                    with ⟨w, hw, hLen, hImg⟩
                  exact ⟨w, hw, hLen, by simpa [Finset.pair_comm] using hImg⟩
                · rcases route_private hq hqNot₁ hp hpNot₂ hr hrNot₁ hs hsNot₂
                    with ⟨w, hw, hLen, hImg⟩
                  exact ⟨w, hw, hLen, by simpa [Finset.pair_comm] using hImg⟩
                · rcases route_private hq hqNot₁ hp hpNot₂ hs hsNot₁ hr hrNot₂
                    with ⟨w, hw, hLen, hImg⟩
                  exact ⟨w, hw, hLen, by simpa [Finset.pair_comm] using hImg⟩

end SubalphabetConnectivity

section GlobalPairRouting

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- **Sharpened Unordered-Pair Routing Bound (`4 n - 9` vs. Ruszil's `6 n`)**:
In any `n`-state automaton `A` (`n ≥ 3`) with a coinciding-cycle subalphabet `Γ` of proper cycles
(`|movedSet A a| < n` for all `a ∈ Γ`), every unordered pair `{p, q}` (`p ≠ q`) reaches every
unordered pair `{r, s}` (`r ≠ s`) by a `Γ`-word of length at most `4 n - 9`. -/
theorem exists_pair_routing_word (A : Automaton Q α) (Γ : Set α)
    (hCC : HasCoincidingCycles A Γ)
    (hCard : 3 ≤ Fintype.card Q)
    (hProper : ∀ a ∈ Γ, (movedSet A a).card < Fintype.card Q)
    {p q r s : Q} (hpq : p ≠ q) (hrs : r ≠ s) :
    ∃ w : List α, WordIn Γ w ∧
      w.length ≤ 4 * Fintype.card Q - 9 ∧
      A.image ({p, q} : Finset Q) w = {r, s} := by
  classical
  choose wordFn hWordIn hWordEval using hCC.stronglyConnected
  let S₀ : Finset α :=
    (Finset.univ : Finset (Q × Q)).biUnion (fun pair => (wordFn pair.1 pair.2).toFinset)
  have hS₀Sub : (↑S₀ : Set α) ⊆ Γ := by
    intro c hc
    rcases Finset.mem_biUnion.mp hc with ⟨pair, _, hcW⟩
    exact hWordIn pair.1 pair.2 c (List.mem_toFinset.mp hcW)
  have hS₀Conn : ∀ x y : Q, ReachOn A S₀ x y := by
    intro x y
    refine ⟨wordFn x y, ?_, hWordEval x y⟩
    intro c hc
    exact Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_univ _, List.mem_toFinset.mpr hc⟩
  have hS₀Cov : covered A S₀ = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    have hExistsOther : ∃ y : Q, y ≠ x := by
      by_contra hNo
      have hAllEq : ∀ y : Q, y = x := fun y => Classical.not_not.mp (not_exists.mp hNo y)
      have hSub : (Finset.univ : Finset Q) ⊆ {x} := by
        intro y _; exact Finset.mem_singleton.mpr (hAllEq y)
      have := Finset.card_le_card hSub
      simp only [Finset.card_univ, Finset.card_singleton] at this
      omega
    rcases hExistsOther with ⟨y, hyx⟩
    rcases hS₀Conn x y with ⟨w, hw, hEval⟩
    by_contra hxNotCov
    have hStay := eval_eq_self_of_not_mem_covered hxNotCov hw
    exact hyx (hEval.symm.trans hStay)
  let valid : Set ℕ :=
    {k : ℕ | ∃ S : Finset α, S ⊆ S₀ ∧ S.card = k ∧ covered A S = Finset.univ ∧
      ∀ x ∈ covered A S, ∀ y ∈ covered A S, ReachOn A S x y}
  have hValidNonempty : valid.Nonempty :=
    ⟨S₀.card, S₀, Finset.Subset.refl _, rfl, hS₀Cov, fun x _ y _ => hS₀Conn x y⟩
  rcases Nat.sInf_mem hValidNonempty with ⟨S, hSS₀, hSCard, hSCov, hSConn⟩
  have hSSubΓ : (↑S : Set α) ⊆ Γ := fun c hc => hS₀Sub (hSS₀ hc)
  have hCovCard : (covered A S).card = Fintype.card Q := by simp [hSCov]
  have hSNonempty : S.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    subst hEmpty
    simp [covered] at hCovCard
    omega
  have hIrred : IsIrredundantConnected A S := by
    refine ⟨fun c hc => hCC.singleCycle c (hSSubΓ hc),
      fun a ha b hb => hCC.coincide a (hSSubΓ ha) b (hSSubΓ hb),
      fun c hc => by rw [hCovCard]; exact hProper c (hSSubΓ hc),
      hSConn, ?_⟩
    intro T hTS hTCov hTConn
    have hTLt : T.card < S.card := Finset.card_lt_card hTS
    have hTSubS₀ : T ⊆ S₀ := Finset.Subset.trans hTS.subset hSS₀
    have hMinLe : sInf valid ≤ T.card :=
      Nat.sInf_le ⟨T, hTSubS₀, rfl, hTCov.trans hSCov, hTConn⟩
    omega
  have hpMem : p ∈ covered A S := by rw [hSCov]; exact Finset.mem_univ p
  have hqMem : q ∈ covered A S := by rw [hSCov]; exact Finset.mem_univ q
  have hrMem : r ∈ covered A S := by rw [hSCov]; exact Finset.mem_univ r
  have hsMem : s ∈ covered A S := by rw [hSCov]; exact Finset.mem_univ s
  rcases IsIrredundantConnected.pair_routing rfl hSNonempty hIrred
      hpMem hqMem hpq hrMem hsMem hrs
    with ⟨w, hwS, hLen, hImg⟩
  rw [hCovCard] at hLen
  exact ⟨w, fun c hc => hSSubΓ (hwS c hc), hLen, hImg⟩

end GlobalPairRouting

end TruthMines.CoincidingCyclesReset
