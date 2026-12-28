module

public import TruthMines.Core.Complexity.SubexponentialSAT.ScheduleCursor

/-! Search all binary seed words, retaining the first accepted genuine
layout. All candidates have polynomially bounded word length and no
additional Boolean assignments are enumerated by this search. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression
open scoped Classical

def goodSeed {d k Q s dv de b : ℕ} (hd : 0<d) (G : ClauseFamily (Fin d×Bool))
    (hDv : d≤2^dv) (hDe : (clauseBase (2*d))^k≤2^de) (xs : List ℕ) : Prop :=
  let z := readSeedPair Q s dv de xs
  let vs := fun i => explicitColorSchedule z.1 (nativeCode d dv hDv i)
  let es := fun i => explicitColorSchedule z.2 (nativeCode ((clauseBase (2*d))^k) de hDe i)
  scheduleGood hd (show 0<2^s by positivity) G vs es b

def seenSeed {d k Q s dv de b : ℕ} (hd : 0<d) (G : ClauseFamily (Fin d×Bool))
    (hDv : d≤2^dv) (hDe : (clauseBase (2*d))^k≤2^de) (hist : List (List ℕ)) : Prop :=
  ∃ xs∈hist,goodSeed (Q:=Q) (s:=s) (b:=b) hd G hDv hDe xs

theorem seenSeed_cons {d k Q s dv de b : ℕ} (hd : 0<d) (G : ClauseFamily (Fin d×Bool))
    (hDv : d≤2^dv) (hDe : (clauseBase (2*d))^k≤2^de) (xs : List ℕ) (hist : List (List ℕ)) :
    seenSeed (Q:=Q) (s:=s) (b:=b) hd G hDv hDe (xs::hist) ↔
      goodSeed (Q:=Q) (s:=s) (b:=b) hd G hDv hDe xs ∨ seenSeed (Q:=Q) (s:=s) (b:=b) hd G hDv hDe hist := by
  unfold seenSeed
  constructor
  · rintro ⟨w,hw,hg⟩
    rcases List.mem_cons.mp hw with rfl|hw
    · exact Or.inl hg
    · exact Or.inr ⟨w,hw,hg⟩
  · rintro (hg|⟨w,hw,hg⟩)
    · exact ⟨xs,by simp,hg⟩
    · exact ⟨w,List.mem_cons_of_mem _ hw,hg⟩

structure SearchState {d k Q s dv de b B : ℕ} (hd : 0<d) (G : ClauseFamily (Fin d×Bool))
    (hDv : d≤2^dv) (hDe : (clauseBase (2*d))^k≤2^de) (hist : List (List ℕ))
    (M : Registers Scalar Buffer) : Prop where
  source : ScheduleSource (k:=k) G Q s dv de b B M
  flag : M.scalar scheduleFound=(if seenSeed (Q:=Q) (s:=s) (b:=b) hd G hDv hDe hist then 1 else 0)
  accepted : seenSeed (Q:=Q) (s:=s) (b:=b) hd G hDv hDe hist →
    ∃ vs : Fin d→Fin Q→Fin (2^s),∃ es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin (2^s),
      ScheduleTables hd (show 0<2^s by positivity) G vs es M ∧
      scheduleGood hd (show 0<2^s by positivity) G vs es b

def scheduleCandidate (Q s : ℕ) : Stmt Scalar Buffer :=
  .ifNonzero scheduleFound .skip (.seq (tablesCompute Q s) (scheduleTest Q s))

def scheduleCandidateCost (Q s d k dv de : ℕ) : ℕ :=
  tablesComputeCost Q s d k dv de+scheduleTestCost Q s+2

theorem scheduleCandidate_run {d k Q s dv de b B : ℕ} (hd : 0<d) (G : ClauseFamily (Fin d×Bool))
    (hDv : d≤2^dv) (hDe : (clauseBase (2*d))^k≤2^de) (hB : ScheduleBounds d k Q s B)
    (hist : List (List ℕ)) (xs : List ℕ) (M : Registers Scalar Buffer)
    (h : SearchState (Q:=Q) (s:=s) (b:=b) (B:=B) hd G hDv hDe hist M)
    (hReady : RadixMachine.Ready seedRoles seedBuffer seedTotalLen B 2 (seedPairLength Q s dv de) (seedPairLength Q s dv de) xs M) :
    ∃ N u,u≤scheduleCandidateCost Q s d k dv de ∧ Run B (scheduleCandidate Q s) M N u ∧
      RadixMachine.Ready seedRoles seedBuffer seedTotalLen B 2 (seedPairLength Q s dv de) (seedPairLength Q s dv de) xs N ∧
      SearchState (Q:=Q) (s:=s) (b:=b) (B:=B) hd G hDv hDe (xs::hist) N := by
  by_cases hSeen : seenSeed (Q:=Q) (s:=s) (b:=b) hd G hDv hDe hist
  · have hTrue : 0<M.scalar scheduleFound := by simp [h.flag,hSeen]
    have hNew := (seenSeed_cons (Q:=Q) (s:=s) (b:=b) hd G hDv hDe xs hist).mpr (Or.inr hSeen)
    exact ⟨M,2,by unfold scheduleCandidateCost; omega,Run.ifTrue hTrue (Run.skip M),hReady,
      ⟨h.source,by simp [h.flag,hSeen,hNew],fun _ => h.accepted hSeen⟩⟩
  · have hFalse : M.scalar scheduleFound=0 := by simp [h.flag,hSeen]
    obtain ⟨V,t,ht,hV,hVD,hVF,hVT⟩ := tablesCompute_run hd G M h.source hB xs hReady.data.digits hReady.length hReady.data.valid
    obtain ⟨N,u,hu,hN,hND,hNT,hNF,hFound⟩ := scheduleTest_run hd G _ _ V hVD hB hVT
    have hNReady := seedReady_afterTest (seedReady_afterTables hReady hVD.widths.bounded hVF) hND.widths.bounded hNF
    have hEquiv : seenSeed (Q:=Q) (s:=s) (b:=b) hd G hDv hDe (xs::hist) ↔ goodSeed (Q:=Q) (s:=s) (b:=b) hd G hDv hDe xs := by
      rw [seenSeed_cons]
      simp [hSeen]
    refine ⟨N,1+(t+u),by unfold scheduleCandidateCost; omega,Run.ifFalse hFalse (Run.seq hV hN),hNReady,⟨hND,?_,?_⟩⟩
    · rw [hFound]
      by_cases hg : goodSeed (Q:=Q) (s:=s) (b:=b) hd G hDv hDe xs
      · have hNew := hEquiv.mpr hg
        have hGood : scheduleGood hd (show 0<2^s by positivity) G _ _ b := hg
        simp only [hGood,ite_true,hNew]
      · have hNew : ¬seenSeed (Q:=Q) (s:=s) (b:=b) hd G hDv hDe (xs::hist) := fun he => hg (hEquiv.mp he)
        have hNo : ¬scheduleGood hd (show 0<2^s by positivity) G _ _ b := hg
        simp only [hNo,ite_false,hNew]
    · intro hNew
      exact ⟨_,_,hNT,hEquiv.mp hNew⟩

def scheduleSearch (Q s : ℕ) : Stmt Scalar Buffer :=
  .seq (.set scheduleFound (.constant 0))
    (.seq (RadixMachine.init seedRoles seedBuffer seedTotalLen seedTotalLen 2)
      (RadixMachine.visitExpr seedRoles seedBuffer seedTotalLen (by decide) (scheduleCandidate Q s)))

def scheduleSearchCost (Q s d k dv de : ℕ) : ℕ :=
  let len := seedPairLength Q s dv de
  2+RadixMachine.initCost (A:=Buffer) seedRoles seedTotalLen seedTotalLen 2 len+
    (scheduleCandidateCost Q s d k dv de+13*len+5)*(validRadixWords 2 len len).card+1

theorem scheduleSearch_run {d k Q s dv de b B : ℕ} (hd : 0<d) (G : ClauseFamily (Fin d×Bool))
    (M : Registers Scalar Buffer) (h : ScheduleSource (k:=k) G Q s dv de b B M) (hB : ScheduleBounds d k Q s B)
    (hExist : ∃ xs∈validRadixWords 2 (seedPairLength Q s dv de) (seedPairLength Q s dv de),
      goodSeed (Q:=Q) (s:=s) (b:=b) hd G h.widths.vbound.le h.widths.ebound.le xs) :
    ∃ N u,u≤scheduleSearchCost Q s d k dv de ∧ Run B (scheduleSearch Q s) M N u ∧
      ScheduleSource (k:=k) G Q s dv de b B N ∧ N.scalar scheduleFound=1 ∧
      ∃ vs : Fin d→Fin Q→Fin (2^s),∃ es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin (2^s),
        ScheduleTables hd (show 0<2^s by positivity) G vs es N ∧
        scheduleGood hd (show 0<2^s by positivity) G vs es b := by
  let len := seedPairLength Q s dv de
  let P hist N := SearchState (Q:=Q) (s:=s) (b:=b) (B:=B) hd G h.widths.vbound.le h.widths.ebound.le hist N
  let V := M.setScalar scheduleFound 0
  have hV : Run B (.set scheduleFound (.constant 0)) M V 2 := Run.set M _ _ (Nat.zero_le _)
  have hVD := h.setFound 0 (Nat.zero_le _)
  obtain ⟨W,t,ht,hW,hWR,hWF⟩ := RadixMachine.init_run seedRoles seedBuffer seedTotalLen seedTotalLen B 2 len len
    (by decide) hB.boundTwo (by decide) (by decide) V hVD.widths.bounded hVD.widths.length hVD.widths.length
  have hWD := hVD.reframeCursor hWR.data.bounded hWF
  have hStart : P [] W := by
    refine ⟨hWD,?_,?_⟩
    · rw [hWF.1 scheduleFound (by decide)]
      simp [V,seenSeed]
    · simp [seenSeed]
  have hStable : ∀ hist V N,RadixMachine.SamePayload seedRoles seedBuffer V N → BoundedLanguage.Bounded B N → P hist V → P hist N := by
    intro hist V N hf hNb hVP
    refine ⟨hVP.source.reframeCursor hNb hf,(hf.1 _ (by decide)).trans hVP.flag,?_⟩
    intro hs
    obtain ⟨vs,es,hT,hGood⟩ := hVP.accepted hs
    exact ⟨vs,es,hT.reframeCursor hf,hGood⟩
  have hBody : ∀ hist xs V,RadixMachine.Ready seedRoles seedBuffer seedTotalLen B 2 len len xs V→P hist V→
      ∃ N u,u≤scheduleCandidateCost Q s d k dv de ∧ Run B (scheduleCandidate Q s) V N u ∧
        RadixMachine.Ready seedRoles seedBuffer seedTotalLen B 2 len len xs N ∧ P (xs::hist) N :=
    fun hist xs V hr hi => scheduleCandidate_run hd G h.widths.vbound.le h.widths.ebound.le hB hist xs V hi hr
  have hLenB : len≤B := by dsimp only [len]; rw [← h.widths.length]; exact h.widths.bounded.scalar _
  obtain ⟨N,l,u,_,hList,hu,hN,_,hNP⟩ := RadixMachine.visitExpr_all_framed seedRoles seedBuffer seedTotalLen
    (by decide) B 2 len len (scheduleCandidateCost Q s d k dv de) (by decide) hLenB (scheduleCandidate Q s)
    P hStable hBody W hWR hStart
  obtain ⟨xs,hxs,hg⟩ := hExist
  have hSeen : seenSeed (Q:=Q) (s:=s) (b:=b) hd G h.widths.vbound.le h.widths.ebound.le l.reverse := by
    refine ⟨xs,?_ ,hg⟩
    rw [List.mem_reverse,←List.mem_toFinset,hList]
    exact hxs
  refine ⟨N,2+(t+u),?_,Run.seq hV (Run.seq hW hN),hNP.source,by simp [hNP.flag,hSeen],hNP.accepted hSeen⟩
  unfold scheduleSearchCost
  dsimp only
  dsimp only [len] at ht hu
  omega

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
