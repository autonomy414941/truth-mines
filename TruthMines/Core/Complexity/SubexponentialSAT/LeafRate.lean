module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafCapacity

/-! Uniform subexponential time bound for the complete real leaf
program. The exponent comes exclusively from the already verified
finite term-count theorem, not from an unspecified algorithm oracle. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression
open scoped Classical

theorem natSup_cast_le {ι : Type} [DecidableEq ι] (I : Finset ι) (f : ι→ℕ) (r : ℝ) (hr : 0≤r)
    (h : ∀ i∈I,(f i : ℝ)≤r) : ((I.sup f : ℕ) : ℝ)≤r := by
  induction I using Finset.induction_on with
  | empty => simpa using hr
  | insert i I hi ih =>
    rw [Finset.sup_insert]
    change ((max (f i) (I.sup f) : ℕ) : ℝ)≤r
    rw [Nat.cast_max]
    exact max_le (h i (mem_insert_self ..)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem selectedLayout_rate {d k C s v : ℕ} (hv : 2≤v) (G : ClauseFamily (Fin d×Bool))
    (hOcc : ∀ l : Fin d×Bool,(G.filter fun c => l∈c).card≤C)
    (L : Context d k (v^4) (2^s) (copyBudget (v^4) (2^s) (Fintype.card (LiteralIndex G))))
    (hG : L.G=G) (hM : incidenceThreshold k C (v^4) s≤Fintype.card (LiteralIndex G))
    (hGroup : ∀ t : Fin (v^4),∀ a : Fin (2^s),Fintype.card (GroupVariables (fun x => L.L.varSchedule x t) a)*2^s≤2*d)
    (a ε : ℝ) (ha : 0<a) (ha1 : a≤1)
    (hRate : enumerationRate ((2:ℝ)^s) v a ((2*C : ℕ) : ℝ)≤ε) :
    (separatedMax L (v^3) (interpolationOrder (v^4) (v^3) (Fintype.card (LiteralIndex G))) : ℝ)≤
      (2:ℝ)^s*Real.exp (ε*d) := by
  let Q := v^4
  let g := 2^s
  let D := (g*g)^Q
  let m := Fintype.card (LiteralIndex G)
  let J := interpolationOrder Q (v^3) m
  have hg : 0<g := by dsimp [g]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  have hDle : D≤m := by
    calc
      D ≤ D^2 := by nlinarith
      _ ≤ (2*C+k+1)*D^2 := by exact Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ m := hM
  have hCopies := copyBudget_bound hg hDle
  have hCopySize : copyBudget Q g m*Fintype.card (ArrayLabel (Fin Q) (Fin g))≤3*Fintype.card (LiteralIndex L.G) := by
    rw [hG,show Fintype.card (ArrayLabel (Fin Q) (Fin g))=D by simp [ArrayLabel,D]]
    exact hCopies
  have hInc : Fintype.card (LiteralIndex L.G)≤(2*C)*Fintype.card (Fin d) := by
    rw [hG]
    exact familyIncidences_card G C hOcc
  have hEach (t : Fin Q) (j : Fin J) : (separatedEnumerationCount L.L (v^3) t j.val : ℝ)≤(2:ℝ)^s*Real.exp (ε*d) := by
    have hJ : j.val*Q≤Fintype.card (LiteralIndex L.G)*(2*v^3) := by
      rw [hG]
      have hh := j.isLt
      change j.val<m*(2*v^3)/Q+1 at hh
      exact (Nat.mul_le_mul_right Q (show j.val≤m*(2*v^3)/Q by omega)).trans (Nat.div_mul_le_self _ _)
    have hGroup' (b : Fin g) :
        (Fintype.card (GroupVariables (fun x => L.L.varSchedule x t) b) : ℝ)≤2*Fintype.card (Fin d)/(2:ℝ)^s := by
      apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^s)).mpr
      simp only [Fintype.card_fin]
      exact_mod_cast hGroup t b
    have hh := separatedEnumeration_le_rate hv (familyIncidences L.G).variableOf (familyIncidences L.G).clauseOf
      L.L t j.val (2*C) a ha ha1 hInc hCopySize hGroup' hJ
    refine hh.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    simp only [Fintype.card_fin]
    calc
      _ ≤ d*ε := mul_le_mul_of_nonneg_left hRate (by positivity)
      _ = _ := by ring
  unfold separatedMax
  exact natSup_cast_le _ _ _ (by positivity) (fun t _ => natSup_cast_le _ _ _ (by positivity) (fun j _ => hEach t j))

noncomputable def overallLeafEnvelope (k C Q s R c B : ℕ) : ℕ :=
  leafOverheadEnvelope k C Q s B+groupedPrepareEnvelope Q s R c B+primeScanEnvelope Q (2^s) R B+
    fallbackEnvelope (fallbackBudget k C Q s) B+((zeroLeafExpr k).slots+2)

theorem overallLeafEnvelope_poly (k C Q s R c : ℕ) : PolyBound (overallLeafEnvelope k C Q s R c) := by
  unfold overallLeafEnvelope
  exact (((((leafOverheadEnvelope_poly k C Q s).add (groupedPrepareEnvelope_poly Q s R c)).add
    (primeScanEnvelope_poly Q (2^s) R)).add (fallbackEnvelope_poly (fallbackBudget k C Q s))).add
      (PolyBound.const _))

theorem exists_leafDecide_rate (k C : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ s v c e : ℕ,∃ A : ℝ,2≤v ∧ 0<c ∧ 0<A ∧
      ∀ {d B : ℕ} (G : ClauseFamily (Fin d×Bool)) (_hw : ∀ c∈G,c.card≤k)
        (_hOcc : ∀ l : Fin d×Bool,(G.filter fun c => l∈c).card≤C)
        (M : Registers Scalar Buffer),LeafSource (k:=k) G B M →
        leafCapacity k C (v^4) s (v^3) c d≤B →
        ∃ N t,Run B (leafDecide k C (v^4) s (v^3) c) M N t ∧ BoundedLanguage.Bounded B N ∧
          N.scalar leafFound=(if ∃ x : Fin d→Bool,Covers G (trueLiterals x) then 1 else 0) ∧
          (t:ℝ)≤A*((B:ℝ)+1)^e*Real.exp (ε*d) := by
  obtain ⟨s,v,hv,a,ha,ha1,hRate⟩ := exists_small_enumerationRate (2*C) ε hε
  let Q := v^4
  let R := v^3
  let g := 2^s
  have hQ : 0<Q := by dsimp [Q]; positivity
  obtain ⟨c,hc,_,hPrime⟩ := exists_primeScanLaw Q g R (2*C)
  obtain ⟨p,e,hp⟩ := overallLeafEnvelope_poly k C Q s R c
  obtain ⟨Af,hAf,hFall⟩ := boundedWeight_fallback_rate (fallbackBudget k C Q s) ε hε
  let A : ℝ := ((p:ℝ)+1)*((2:ℝ)^s+Af+1)
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨s,v,c,e,A,hv,hc,hA,?_⟩
  intro d B G hw hOcc M h hCap
  have hInc : Fintype.card (LiteralIndex G)≤2*C*d := by simpa using familyIncidences_card G C hOcc
  have hB := leafBounds_of_capacity hQ hInc hCap
  obtain ⟨N,t,hN,hNb,hFound,hCost⟩ := leafDecide_run G hw hOcc M h hB hPrime
  refine ⟨N,t,hN,hNb,hFound,?_⟩
  let env := overallLeafEnvelope k C Q s R c B
  have hEnv : (env:ℝ)≤(p:ℝ)*((B:ℝ)+1)^e := by exact_mod_cast hp B
  have hExp : 1≤Real.exp (ε*d) := Real.one_le_exp (by positivity)
  have hdB : d≤B := h.variables' ▸ h.bounded.scalar variableCount
  have hfB : (clauseBase (2*d))^k≤B := h.factors ▸ h.bounded.scalar factorCount
  have hnB : (clauseBase (2*d))^k*(2*d)≤B := h.span ▸ h.bounded.scalar slotCount
  have hScale (r : ℝ) (hr : 0≤r) (hr' : r≤(2:ℝ)^s+Af+1) :
      (env:ℝ)*(r*Real.exp (ε*d))≤A*((B:ℝ)+1)^e*Real.exp (ε*d) := by
    have hp' : (env:ℝ)≤((p:ℝ)+1)*((B:ℝ)+1)^e := hEnv.trans (by gcongr; linarith)
    calc
      _ ≤ (((p:ℝ)+1)*((B:ℝ)+1)^e)*(((2:ℝ)^s+Af+1)*Real.exp (ε*d)) :=
        mul_le_mul hp' (mul_le_mul_of_nonneg_right hr' (by positivity)) (by positivity) (by positivity)
      _ = _ := by unfold A; ring
  have hOver : leafOverhead d k C Q s≤leafOverheadEnvelope k C Q s B := leafOverhead_le hnB
  cases hCost with
  | zero _ hu =>
    have hNat : t≤env := hu.trans (by unfold env overallLeafEnvelope; dsimp only [g] at *; omega)
    calc
      (t:ℝ)≤env := by exact_mod_cast hNat
      _ ≤ (env:ℝ)*(1*Real.exp (ε*d)) := by
        simp only [one_mul]
        calc
          (env:ℝ) = env*1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hExp (by positivity)
      _ ≤ _ := hScale 1 (by norm_num) (by linarith [show 0≤(2:ℝ)^s by positivity,hAf.le])
  | fallback hu =>
    let n := (validRadixWords 2 d (fallbackBudget k C Q s)).card
    have hPos : 0<n := validBinaryWords_pos _ _
    have hFallCost := fallbackSearchCost_le (R:=fallbackBudget k C Q s) hdB hfB hnB
    have hNat : t≤env*n := by
      calc
        _ ≤ leafOverheadEnvelope k C Q s B+fallbackEnvelope (fallbackBudget k C Q s) B*n := hu.trans (Nat.add_le_add hOver hFallCost)
        _ ≤ (leafOverheadEnvelope k C Q s B+fallbackEnvelope (fallbackBudget k C Q s) B)*n := by
          rw [Nat.add_mul]
          exact Nat.add_le_add (absorbConst _ _ hPos) le_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ (by unfold env overallLeafEnvelope; dsimp only [g] at *; omega)
    calc
      (t:ℝ)≤(env:ℝ)*(n:ℝ) := by exact_mod_cast hNat
      _ ≤ (env:ℝ)*(Af*Real.exp (ε*d)) := mul_le_mul_of_nonneg_left (hFall d) (by positivity)
      _ ≤ _ := hScale Af hAf.le (by linarith [show 0≤(2:ℝ)^s by positivity])
  | grouped L hCG hdv hde hM hGroup hu =>
    let J := interpolationOrder Q R (Fintype.card (LiteralIndex G))
    let n := separatedMax L R J
    have hPos : 0<n := separatedMax_pos L R J hQ (interpolationOrder_pos _ _ _)
    have hSep : (n:ℝ)≤(2:ℝ)^s*Real.exp (ε*d) := selectedLayout_rate hv G hOcc L hCG hM hGroup a ε ha ha1 hRate.le
    have hPrepare := groupedPrepareCost_le hdB hfB hnB hdv hde hB.grouped.widthV hB.grouped.widthE hB.grouped.seedLength (Q:=Q) (s:=s) (R:=R) (c:=c)
    have hSizes : LeafRuntimeSizes L R J B :=
      ⟨hnB,hfB,hdB,hB.grouped.sizes.boundCopies,hB.grouped.sizes.boundOrder,hB.grouped.word⟩
    have hPrimeCost := primeScanCost_le_envelope L hQ (interpolationOrder_pos _ _ _) hB.grouped.sizes.boundCutoff hSizes
    have hNat : t≤env*n := by
      calc
        _ ≤ leafOverheadEnvelope k C Q s B+groupedPrepareEnvelope Q s R c B+primeScanEnvelope Q g R B*n :=
          hu.trans (Nat.add_le_add (Nat.add_le_add hOver hPrepare) hPrimeCost)
        _ ≤ (leafOverheadEnvelope k C Q s B+groupedPrepareEnvelope Q s R c B+primeScanEnvelope Q g R B)*n := by
          conv_rhs => rw [Nat.add_mul]
          exact Nat.add_le_add (absorbConst _ _ hPos) le_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ (by unfold env overallLeafEnvelope; dsimp only [g] at *; omega)
    calc
      (t:ℝ)≤(env:ℝ)*(n:ℝ) := by exact_mod_cast hNat
      _ ≤ (env:ℝ)*((2:ℝ)^s*Real.exp (ε*d)) := mul_le_mul_of_nonneg_left hSep (by positivity)
      _ ≤ _ := hScale _ (by positivity) (by linarith [hAf.le])

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
