import TruthMines.ShannonCapacitySevenCycle.TileSoundness

/-!
# Soundness of the Three-Rule `C₇^{\boxtimes d}` Code Grammar (`letter`, `mixed`, `product`)

Connects the pure-kernel evaluators of `GrammarEvaluator.lean` and `TileSoundness.lean` to actual
finite independent word sets (`Finset (Fin d → Fin 7)`) in `strongPower (SimpleGraph.cycleGraph 7) d`:

1. `ValidShape d nG sizes sepByA`: every state `u < nG` denotes an explicit code
   `words u : Finset (Fin d → Fin 7)` of pairwise `WordSeparated (cycleGraph 7)` words with exact
   cardinality `(words u).card = sizes.getD 0 u`, and every `1`-bit `sepBit sepByA u v = true`
   certifies pairwise `WordSeparated (cycleGraph 7)` separation between `words u` and `words v`.
2. Coordinate re-indexing `castWord (h : d₁ = d₂)` and strict associativity of `Fin.addCases`
   word concatenation (`castWord_concatWords_assoc`), establishing that re-parenthesized binary
   product decompositions of equal total width (such as the width-`55` and width-`80`
   re-parenthesizations) denote identical flat word sets in `Fin d → Fin 7`.
3. Closed soundness theorems for all grammar rules (`validShape_of_letter`, `validShape_of_mixed`,
   `validShape_of_directProduct`, `validShape_of_tiledProduct`, `validShape_of_singleBatchProduct`)
   and the root capacity bridge `shannonCapacity_sevenCycle_gt_of_validShape`.
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable section

open SimpleGraph

/-! ## 1. Coordinate Re-Indexing, Associativity of `concatWords`, and Finite Term Unions -/

/-- Re-index a `d₁`-letter word along an equality `h : d₁ = d₂` into `Fin d₂ → α`. -/
def castWord {α : Type*} {d₁ d₂ : ℕ} (h : d₁ = d₂) (w : Fin d₁ → α) : Fin d₂ → α :=
  fun i => w (Fin.cast h.symm i)

theorem castWord_injective {α : Type*} {d₁ d₂ : ℕ} (h : d₁ = d₂) :
    Function.Injective (castWord (α := α) h) := by
  intro w₁ w₂ hEq
  funext j
  have hj := congrFun hEq (Fin.cast h j)
  simpa [castWord] using hj

theorem wordSeparated_castWord {α : Type*} {G : SimpleGraph α} {d₁ d₂ : ℕ} (h : d₁ = d₂)
    {f g : Fin d₁ → α} (hsep : WordSeparated G f g) :
    WordSeparated G (castWord h f) (castWord h g) := by
  rcases hsep with ⟨i, hne, hnadj⟩
  refine ⟨Fin.cast h i, ?_, ?_⟩
  · simpa [castWord] using hne
  · simpa [castWord] using hnadj

theorem concatWords_apply_lt {α : Type*} {d₁ d₂ : ℕ} (u : Fin d₁ → α) (v : Fin d₂ → α)
    (i : Fin (d₁ + d₂)) (hi : i.val < d₁) :
    concatWords u v i = u ⟨i.val, hi⟩ := by
  trans concatWords u v (Fin.castAdd d₂ ⟨i.val, hi⟩)
  · congr 1
  · exact concatWords_castAdd u v ⟨i.val, hi⟩

theorem concatWords_apply_ge {α : Type*} {d₁ d₂ : ℕ} (u : Fin d₁ → α) (v : Fin d₂ → α)
    (i : Fin (d₁ + d₂)) (hi : d₁ ≤ i.val) :
    concatWords u v i = v ⟨i.val - d₁, by omega⟩ := by
  trans concatWords u v (Fin.natAdd d₁ ⟨i.val - d₁, by omega⟩)
  · congr 1; ext; simp; omega
  · exact concatWords_natAdd u v ⟨i.val - d₁, by omega⟩

/-- Word concatenation via `Fin.addCases` is strictly associative on flat `Fin d → α` tuples:
left-associated `(u ++ v) ++ w` and right-associated `u ++ (v ++ w)` produce the exact same
`Fin d → α` word. -/
theorem castWord_concatWords_assoc {α : Type*} {d₁ d₂ d₃ d₁₂ d₂₃ d : ℕ}
    (h₁₂ : d₁ + d₂ = d₁₂) (h₂₃ : d₂ + d₃ = d₂₃)
    (hL : d₁₂ + d₃ = d) (hR : d₁ + d₂₃ = d)
    (u : Fin d₁ → α) (v : Fin d₂ → α) (w : Fin d₃ → α) :
    castWord hL (concatWords (castWord h₁₂ (concatWords u v)) w) =
      castWord hR (concatWords u (castWord h₂₃ (concatWords v w))) := by
  funext i
  dsimp only [castWord]
  by_cases h1 : i.val < d₁
  · rw [concatWords_apply_lt _ _ _ (by simp; omega)]
    dsimp only [castWord]
    rw [concatWords_apply_lt _ _ _ (by simp; omega),
        concatWords_apply_lt _ _ _ (by simp; omega)]
    rfl
  · by_cases h2 : i.val < d₁ + d₂
    · rw [concatWords_apply_lt _ _ _ (by simp; omega)]
      dsimp only [castWord]
      rw [concatWords_apply_ge _ _ _ (by simp; omega),
          concatWords_apply_ge _ _ _ (by simp; omega)]
      dsimp only [castWord]
      rw [concatWords_apply_lt _ _ _ (by simp; omega)]
      rfl
    · rw [concatWords_apply_ge _ _ _ (by simp; omega),
          concatWords_apply_ge _ _ _ (by simp; omega)]
      dsimp only [castWord]
      rw [concatWords_apply_ge _ _ _ (by simp; omega)]
      congr 1
      ext
      simp
      omega

/-- Disjoint/general finite union of term word sets across a list of term descriptors. -/
def unionTerms {α τ : Type*} [DecidableEq α] (F : τ → Finset α) : List τ → Finset α
  | [] => ∅
  | t :: rest => F t ∪ unionTerms F rest

theorem mem_unionTerms {α τ : Type*} [DecidableEq α] {F : τ → Finset α} {x : α} :
    ∀ {terms : List τ}, x ∈ unionTerms F terms ↔ ∃ t ∈ terms, x ∈ F t
  | [] => by simp [unionTerms]
  | t :: rest => by
      simp only [unionTerms, Finset.mem_union, mem_unionTerms, List.mem_cons]
      constructor
      · rintro (h | ⟨t', ht', hx⟩)
        · exact ⟨t, Or.inl rfl, h⟩
        · exact ⟨t', Or.inr ht', hx⟩
      · rintro ⟨t', rfl | ht', hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨t', ht', hx⟩

theorem unionTerms_intra_sep {α τ : Type*} [DecidableEq α] {G : SimpleGraph α} {d : ℕ}
    {F : τ → Finset (Fin d → α)} :
    ∀ {terms : List τ},
      (∀ t ∈ terms, ∀ f ∈ F t, ∀ g ∈ F t, f ≠ g → WordSeparated G f g) →
      terms.Pairwise (fun t₁ t₂ => ∀ f ∈ F t₁, ∀ g ∈ F t₂, WordSeparated G f g) →
      ∀ f ∈ unionTerms F terms, ∀ g ∈ unionTerms F terms, f ≠ g → WordSeparated G f g
  | [], _, _, _, hf, _, _, _ => by simp [unionTerms] at hf
  | t :: rest, hIntra, hPair, f, hf, g, hg, hne => by
      simp only [unionTerms, Finset.mem_union] at hf hg
      rcases List.pairwise_cons.mp hPair with ⟨hHeadCross, hTailPair⟩
      rcases hf with hft | hfr
      · rcases hg with hgt | hgr
        · exact hIntra t List.mem_cons_self f hft g hgt hne
        · rcases mem_unionTerms.mp hgr with ⟨t₂, ht₂, hgt₂⟩
          exact hHeadCross t₂ ht₂ f hft g hgt₂
      · rcases hg with hgt | hgr
        · rcases mem_unionTerms.mp hfr with ⟨t₁, ht₁, hft₁⟩
          exact (hHeadCross t₁ ht₁ g hgt f hft₁).symm
        · exact unionTerms_intra_sep
            (fun t' ht' => hIntra t' (List.mem_cons_of_mem _ ht'))
            hTailPair f hfr g hgr hne

theorem unionTerms_card {α τ : Type*} [DecidableEq α] {G : SimpleGraph α} {d : ℕ}
    {F : τ → Finset (Fin d → α)} :
    ∀ {terms : List τ},
      terms.Pairwise (fun t₁ t₂ => ∀ f ∈ F t₁, ∀ g ∈ F t₂, WordSeparated G f g) →
      (unionTerms F terms).card = (terms.map (fun t => (F t).card)).sum
  | [], _ => by simp [unionTerms]
  | t :: rest, hPair => by
      rcases List.pairwise_cons.mp hPair with ⟨hHeadCross, hTailPair⟩
      have hDisj : Disjoint (F t) (unionTerms F rest) := by
        rw [Finset.disjoint_left]
        intro f hft hfr
        rcases mem_unionTerms.mp hfr with ⟨t₂, ht₂, hft₂⟩
        exact (hHeadCross t₂ ht₂ f hft f hft₂).ne rfl
      simp only [unionTerms, List.map_cons, List.sum_cons]
      rw [Finset.card_union_of_disjoint hDisj, unionTerms_card (G := G) hTailPair]

theorem unionTerms_cross_sep {α τ : Type*} [DecidableEq α] {G : SimpleGraph α} {d : ℕ}
    {F : τ → Finset (Fin d → α)} {terms₁ terms₂ : List τ}
    (hCross : ∀ t₁ ∈ terms₁, ∀ t₂ ∈ terms₂, ∀ f ∈ F t₁, ∀ g ∈ F t₂, WordSeparated G f g) :
    ∀ f ∈ unionTerms F terms₁, ∀ g ∈ unionTerms F terms₂, WordSeparated G f g := by
  intro f hf g hg
  rcases mem_unionTerms.mp hf with ⟨t₁, ht₁, hf₁⟩
  rcases mem_unionTerms.mp hg with ⟨t₂, ht₂, hg₂⟩
  exact hCross t₁ ht₁ t₂ ht₂ f hf₁ g hg₂

/-! ## 2. `ValidShape`, Symmetry Propagation, List-BST Matching, and Root Capacity Bound -/

/-- Semantic validity of a `d`-dimensional shape over `C₇^{\boxtimes d}`: each state `u < nG`
denotes an actual independent word set `words u : Finset (Fin d → Fin 7)` of exact cardinality
`sizes.getD 0 u`, and `sepBit sepByA u v = true` certifies pairwise strong separation between
`words u` and `words v`. -/
def ValidShape (d nG : ℕ) (sizes : BST ℕ) (sepByA : BST (BST ℕ)) : Prop :=
  ∃ words : ℕ → Finset (Fin d → Fin 7),
    (∀ u < nG, ∀ f ∈ words u, ∀ g ∈ words u, f ≠ g →
      WordSeparated (SimpleGraph.cycleGraph 7) f g) ∧
    (∀ u < nG, (words u).card = sizes.getD 0 u) ∧
    (∀ u < nG, ∀ v < nG, sepBit sepByA u v = true →
      ∀ f ∈ words u, ∀ g ∈ words v, WordSeparated (SimpleGraph.cycleGraph 7) f g)

theorem sepByA_sound_of_upper_and_symm {d nG : ℕ} {sepUpperPacked : BST ℕ}
    {sepByA : BST (BST ℕ)} {words : ℕ → Finset (Fin d → Fin 7)}
    (hSymm : ∀ u < nG, SymmRowOK nG sepUpperPacked sepByA u)
    (hUpper : ∀ u < nG, ∀ v ∈ decodeU16 (sepUpperPacked.getD 0 u),
      ∀ f ∈ words u, ∀ g ∈ words v, WordSeparated (SimpleGraph.cycleGraph 7) f g) :
    ∀ u < nG, ∀ v < nG, sepBit sepByA u v = true →
      ∀ f ∈ words u, ∀ g ∈ words v, WordSeparated (SimpleGraph.cycleGraph 7) f g := by
  intro u hu v hv hsep f hf g hg
  rcases (hSymm u hu).2.2 v hsep with ⟨_, hne, hLt, hGt⟩
  rcases Nat.lt_or_gt_of_ne hne with huv | hvu
  · exact hUpper u hu v (hLt huv) f hf g hg
  · have hsepVU : sepBit sepByA v u = true := hGt hvu
    rcases (hSymm v hv).2.2 u hsepVU with ⟨_, _, hLtV, _⟩
    exact (hUpper v hv u (hLtV hvu) g hg f hf).symm


theorem checkListMatchesBST_sound :
    ∀ (xs : List ℕ) (t : BST ℕ) (idx k : ℕ),
      checkListMatchesBST xs t idx = true →
      k < xs.length →
      t.getD 0 (idx + k) = xs.getD k 0
  | [], _, _, _, _, hk => nomatch hk
  | x :: rxs, t, idx, k, hOk, hk => by
      dsimp only [checkListMatchesBST] at hOk
      cases hEq : Nat.beq (t.getD 0 idx) x
      · rw [hEq] at hOk; simp at hOk
      · rw [hEq] at hOk
        simp only [↓reduceIte, nat_add_eq] at hOk
        have hx : t.getD 0 idx = x := (nat_beq_eq_true _ _).mp hEq
        cases k with
        | zero => simpa using hx
        | succ k' =>
            have hk' : k' < rxs.length := Nat.lt_of_succ_lt_succ hk
            have hRec := checkListMatchesBST_sound rxs t (idx + 1) k' hOk hk'
            have hAdd : idx + (k' + 1) = idx + 1 + k' := by omega
            rw [hAdd]
            simpa using hRec

/-- Closed bridge from `ValidShape` at state `u0 < nG` to `shannonCapacity_gt_of_indepSet`. -/
theorem shannonCapacity_sevenCycle_gt_of_validShape
    {d nG u0 M p q : ℕ} {sizes : BST ℕ} {sepByA : BST (BST ℕ)}
    (hd : 0 < d) (hu0 : u0 < nG)
    (hValid : ValidShape d nG sizes sepByA)
    (hM : M ≤ sizes.getD 0 u0) (hp : 0 < p) (hStrict : q ^ d < p ^ d * M) :
    (q : ℝ) / (p : ℝ) < shannonCapacity (SimpleGraph.cycleGraph 7) := by
  rcases hValid with ⟨words, hIntra, hCard, _⟩
  have hInd : (strongPower (SimpleGraph.cycleGraph 7) d).IsIndepSet
      ((words u0 : Finset (Fin d → Fin 7)) : Set (Fin d → Fin 7)) :=
    isIndepSet_strongPower_of_pairwise_separated (hIntra u0 hu0)
  have hCardGe : M ≤ (words u0).card := by rw [hCard u0 hu0]; exact hM
  exact shannonCapacity_gt_of_indepSet (SimpleGraph.cycleGraph 7) hd hInd hCardGe hp hStrict

/-! ## 3. Letter Shape Soundness (`d = 1`) -/

def letterSingleton (x : ℕ) : Finset (Fin 1 → Fin 7) :=
  {fun _ => ⟨x % 7, Nat.mod_lt x (by decide)⟩}

private theorem allLetterSepFrom_sound {x : ℕ} :
    ∀ {ys : List ℕ}, allLetterSepFrom x ys = true →
      ∀ y ∈ ys, sevenCycleSepBool x y = true
  | [], _, _, hy => nomatch hy
  | y :: rys, h, z, hz => by
      dsimp only [allLetterSepFrom] at h
      cases hxy : sevenCycleSepBool x y
      · rw [hxy] at h; simp at h
      · rw [hxy] at h
        simp only [↓reduceIte] at h
        rcases List.mem_cons.mp hz with rfl | htl
        · exact hxy
        · exact allLetterSepFrom_sound h z htl

private theorem checkLetterRowIntra_sound :
    ∀ {r : List ℕ}, checkLetterRowIntra r = true →
      (∀ x ∈ r, x < 7) ∧ r.Pairwise (fun x y => sevenCycleSepBool x y = true)
  | [] => fun h => by simp [checkLetterRowIntra] at h
  | [x] => fun h => by
      dsimp only [checkLetterRowIntra] at h
      have hx : x < 7 := by simpa [nat_ble_eq_true, nat_add_eq] using h
      exact ⟨fun z hz => by rcases List.mem_singleton.mp hz with rfl; exact hx,
        List.pairwise_singleton _ _⟩
  | x :: y :: rest => fun h => by
      dsimp only [checkLetterRowIntra] at h
      cases hhd : Bool.and (Nat.ble (Nat.add x 1) y) (allLetterSepFrom x (y :: rest))
      · rw [hhd] at h; simp at h
      · rw [hhd] at h
        simp only [↓reduceIte] at h
        simp only [Bool.and_eq_true, nat_ble_eq_true, nat_add_eq] at hhd
        rcases checkLetterRowIntra_sound h with ⟨hTailLt, hTailPair⟩
        have hyLt : y < 7 := hTailLt y List.mem_cons_self
        have hxLt : x < 7 := by omega
        refine ⟨fun z hz => ?_, List.pairwise_cons.mpr ⟨allLetterSepFrom_sound hhd.2, hTailPair⟩⟩
        rcases List.mem_cons.mp hz with rfl | htl
        · exact hxLt
        · exact hTailLt z htl

private theorem checkLetterCross_sound {xs ys : List ℕ}
    (h : checkLetterCross xs ys = true) :
    ∀ x ∈ xs, ∀ y ∈ ys, sevenCycleSepBool x y = true := by
  unfold checkLetterCross at h
  induction xs with
  | nil => intro _ hx; nomatch hx
  | cons x rxs ih =>
      intro z hz y hy
      unfold checkLetterCross.go at h
      cases h1 : allLetterSepFrom x ys
      · rw [h1] at h; simp at h
      · rw [h1] at h
        simp only [↓reduceIte] at h
        rcases List.mem_cons.mp hz with rfl | htl
        · exact allLetterSepFrom_sound h1 y hy
        · exact ih h z htl y hy

private theorem letterSingleton_sep {x y : ℕ} (hx : x < 7) (hy : y < 7)
    (hsep : sevenCycleSepBool x y = true) :
    ∀ f ∈ letterSingleton x, ∀ g ∈ letterSingleton y,
      WordSeparated (SimpleGraph.cycleGraph 7) f g := by
  intro f hf g hg
  rw [letterSingleton, Finset.mem_singleton] at hf hg
  subst hf; subst hg
  have hxMod : (⟨x % 7, Nat.mod_lt x (by decide)⟩ : Fin 7).val = x := Nat.mod_eq_of_lt hx
  have hyMod : (⟨y % 7, Nat.mod_lt y (by decide)⟩ : Fin 7).val = y := Nat.mod_eq_of_lt hy
  apply wordSeparated_sevenCycle_singleton
  rw [hxMod, hyMod]
  exact hsep

private theorem checkLetterRowsAndSizes_sound :
    ∀ (rrs : List (List ℕ)) (rszs : List ℕ) (u0 : ℕ) (acc : List (ℕ × List ℕ))
      (rowsBST : BST (List ℕ)),
      checkLetterRowsAndSizes rrs rszs u0 acc = some rowsBST →
      rrs.length = rszs.length ∧
      rowsBST = BST.ofSorted (acc.reverse ++
        (List.range rrs.length).map (fun k => (u0 + k, rrs.getD k []))) ∧
      ∀ k < rrs.length,
        checkLetterRowIntra (rrs.getD k []) = true ∧
        (rrs.getD k []).length = rszs.getD k 0
  | [], [], _, acc, rowsBST, h => by
      simp only [checkLetterRowsAndSizes, revList_eq, List.append_nil, Option.some.injEq] at h
      refine ⟨rfl, ?_, fun _ hk => nomatch hk⟩
      simpa using h.symm
  | [], _ :: _, _, _, _, h => by simp [checkLetterRowsAndSizes] at h
  | _ :: _, [], _, _, _, h => by simp [checkLetterRowsAndSizes] at h
  | r :: rrs, sz :: rszs, u0, acc, rowsBST, h => by
      dsimp only [checkLetterRowsAndSizes] at h
      cases hhd : Bool.and (checkLetterRowIntra r) (Nat.beq (lenList r 0) sz)
      · rw [hhd] at h; simp at h
      · rw [hhd] at h
        simp only [↓reduceIte, nat_add_eq] at h
        simp only [Bool.and_eq_true, nat_beq_eq_true, lenList_eq, Nat.add_zero] at hhd
        rcases checkLetterRowsAndSizes_sound rrs rszs (u0 + 1) ((u0, r) :: acc) rowsBST h with
          ⟨hLenEq, hBST, hTail⟩
        refine ⟨by simp [hLenEq], ?_, fun k hk => ?_⟩
        · rw [hBST]
          congr 1
          rw [List.reverse_cons, List.append_assoc]
          congr 1
          rw [List.length_cons, List.range_succ_eq_map]
          simp only [List.map_cons, List.getD_cons_zero, Nat.add_zero, List.singleton_append, List.cons.injEq,
            true_and, List.map_map]
          apply List.map_congr_left
          intro i _
          simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 i]
        · cases k with
          | zero => simpa using hhd
          | succ k' => exact hTail k' (Nat.lt_of_succ_lt_succ hk)

private theorem checkLetterUpper_sound (nG : ℕ) (rowsBST : BST (List ℕ))
    (sepUpperPacked : BST ℕ) :
    ∀ (k u : ℕ), checkLetterUpper nG rowsBST sepUpperPacked k u = true →
      ∀ u', u ≤ u' → u' < min nG (u + k) →
        ∀ v ∈ decodeU16 (sepUpperPacked.getD 0 u'),
          v < nG ∧ checkLetterCross (rowsBST.getD [] u') (rowsBST.getD [] v) = true
  | 0, u, _, u', hu1, hu2 => by omega
  | k + 1, u, h, u', hu1, hu2 => by
      dsimp only [checkLetterUpper] at h
      have huLtNG : u < nG := by omega
      have hbleF : Nat.ble nG u = false := (nat_ble_eq_false nG u).mpr huLtNG
      rw [hbleF] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hUnp : unpackU16Opt (sepUpperPacked.getD 0 u) with
      | none => rw [hUnp] at h; simp at h
      | some vs =>
          rw [hUnp] at h
          dsimp only at h
          cases hAsc : Bool.not (Bool.and (isStrictAsc vs (Nat.add u 1)) (allLtBound nG vs))
          · rw [hAsc] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            simp only [Bool.not_eq_false', Bool.and_eq_true] at hAsc
            have hVsSound : ∀ {l : List ℕ},
                checkLetterUpper.checkVs rowsBST (rowsBST.getD [] u) l = true →
                ∀ v ∈ l, checkLetterCross (rowsBST.getD [] u) (rowsBST.getD [] v) = true := by
              intro l hl v hv
              induction l with
              | nil => nomatch hv
              | cons hd tl ih =>
                  unfold checkLetterUpper.checkVs at hl
                  cases hc : checkLetterCross (rowsBST.getD [] u) (rowsBST.getD [] hd)
                  · rw [hc] at hl; simp at hl
                  · rw [hc] at hl
                    simp only [↓reduceIte] at hl
                    rcases List.mem_cons.mp hv with rfl | htl
                    · exact hc
                    · exact ih hl htl
            cases hChk : checkLetterUpper.checkVs rowsBST (rowsBST.getD [] u) vs
            · rw [hChk] at h; simp at h
            · rw [hChk] at h
              simp only [↓reduceIte, nat_add_eq] at h
              rcases Nat.eq_or_lt_of_le hu1 with rfl | huGt
              · intro v hvDec
                rw [← unpackU16Opt_eq_some hUnp] at hvDec
                exact ⟨allLtBound_spec hAsc.2 v hvDec, hVsSound hChk v hvDec⟩
              · exact checkLetterUpper_sound nG rowsBST sepUpperPacked k (u + 1) h u'
                  huGt (by omega)
          · rw [hAsc] at h; simp at h

theorem validShape_of_letter {nG : ℕ} {rows : List (List ℕ)} {sizes : List ℕ}
    {sizesBST sepUpperPacked : BST ℕ} {sepByA : BST (BST ℕ)}
    (hnG : nG ≤ 16383)
    (hOk : checkLetterShape nG rows sizes sepUpperPacked sepByA = true)
    (hSz : checkListMatchesBST sizes sizesBST 0 = true) :
    ValidShape 1 nG sizesBST sepByA := by
  unfold checkLetterShape at hOk
  cases hLen : Bool.not (Nat.beq (lenList rows 0) nG)
  · rw [hLen] at hOk
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    simp only [Bool.not_eq_false', nat_beq_eq_true, lenList_eq, Nat.add_zero] at hLen
    cases hRS : checkLetterRowsAndSizes rows sizes 0 [] with
    | none => rw [hRS] at hOk; simp at hOk
    | some rowsBST =>
        rw [hRS] at hOk
        simp only [Bool.and_eq_true] at hOk
        rcases hOk with ⟨hUpOk, hSymmOk⟩
        rcases checkLetterRowsAndSizes_sound rows sizes 0 [] rowsBST hRS with
          ⟨hSizesLen, hBSTDef, hRowSpec⟩
        simp only [List.reverse_nil, List.nil_append, Nat.zero_add, hLen] at hBSTDef
        have hRowsGet : ∀ u < nG, rowsBST.getD [] u = rows.getD u [] := by
          intro u hu
          rw [hBSTDef]
          have hPair : ((List.range nG).map (fun k => (k, rows.getD k []))).Pairwise
              (fun p q => p.1 < q.1) := by
            rw [List.pairwise_map]; exact List.pairwise_lt_range
          have hPLen : ((List.range nG).map (fun k => (k, rows.getD k []))).length ≤ 16383 := by
            simp [hnG]
          rw [BST.getD_ofSorted _ hPair hPLen [] u]
          exact assocGetD_eq_of_mem hPair []
            (List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩)
        let words : ℕ → Finset (Fin 1 → Fin 7) :=
          fun u => unionTerms letterSingleton (rows.getD u [])
        refine ⟨words, ?_, ?_, ?_⟩
        · intro u hu
          have huR : u < rows.length := by omega
          rcases checkLetterRowIntra_sound (hRowSpec u huR).1 with ⟨hLt7, hPair⟩
          refine unionTerms_intra_sep ?_ ?_
          · intro x _ f hf g hg hne
            rw [letterSingleton, Finset.mem_singleton] at hf hg
            exact False.elim (hne (hf.trans hg.symm))
          · exact List.Pairwise.imp_of_mem
              (fun {x y} hx hy hxy => letterSingleton_sep (hLt7 x hx) (hLt7 y hy) hxy) hPair
        · intro u hu
          have huR : u < rows.length := by omega
          have huS : u < sizes.length := by omega
          rcases checkLetterRowIntra_sound (hRowSpec u huR).1 with ⟨hLt7, hPair⟩
          have hPairSep := List.Pairwise.imp_of_mem
            (fun {x y} hx hy hxy => letterSingleton_sep (hLt7 x hx) (hLt7 y hy) hxy) hPair
          dsimp only [words]
          rw [unionTerms_card (G := SimpleGraph.cycleGraph 7) hPairSep]
          have hCard1 : ((rows.getD u []).map (fun x => (letterSingleton x).card)).sum =
              (rows.getD u []).length := by
            have hMap : (rows.getD u []).map (fun x => (letterSingleton x).card) =
                (rows.getD u []).map (fun _ => 1) := by
              apply List.map_congr_left; intro x _; rfl
            rw [hMap]; simp
          rw [hCard1, (hRowSpec u huR).2]
          have hMatch := checkListMatchesBST_sound sizes sizesBST 0 u hSz huS
          rw [Nat.zero_add] at hMatch
          exact hMatch.symm
        · have hSymmAll : ∀ u < nG, SymmRowOK nG sepUpperPacked sepByA u := by
            intro u hu
            exact checkBandsMatchUpperRange_sound hSymmOk u (Nat.zero_le u)
              (by simpa using hu)
          refine sepByA_sound_of_upper_and_symm hSymmAll ?_
          intro u hu v hvDec
          rcases checkLetterUpper_sound nG rowsBST sepUpperPacked nG 0 hUpOk u
              (Nat.zero_le u) (by simpa using hu) v hvDec with ⟨hvLt, hCross⟩
          rw [hRowsGet u hu, hRowsGet v hvLt] at hCross
          have huR : u < rows.length := by omega
          have hvR : v < rows.length := by omega
          have hLtU := (checkLetterRowIntra_sound (hRowSpec u huR).1).1
          have hLtV := (checkLetterRowIntra_sound (hRowSpec v hvR).1).1
          exact unionTerms_cross_sep (fun x hx y hy =>
            letterSingleton_sep (hLtU x hx) (hLtV y hy)
              (checkLetterCross_sound hCross x hx y hy))
  · rw [hLen] at hOk; simp at hOk

/-! ## 4. Mixed Shape Soundness (Disjoint Union Over Arbitrary Source Shapes of Width `d`) -/

private theorem mixedTermPairSep_sound {srcSeps : List (BST (BST ℕ))}
    {t1 t2 : ℕ × ℕ}
    (h : mixedTermPairSep srcSeps pow256BST t1 t2 = true) :
    t1.1 = t2.1 ∧ sepBit (srcSeps.getD t1.1 .empty) t1.2 t2.2 = true := by
  rcases t1 with ⟨s1, i1⟩
  rcases t2 with ⟨s2, i2⟩
  unfold mixedTermPairSep at h
  dsimp only at h
  cases hs : Nat.beq s1 s2
  · rw [hs] at h; simp at h
  · rw [hs] at h
    simp only [↓reduceIte, listGetD_eq_getD, sepBitFast_eq_sepBit] at h
    exact ⟨(nat_beq_eq_true s1 s2).mp hs, h⟩

private theorem allMixedSepFrom_sound {srcSeps : List (BST (BST ℕ))} {t : ℕ × ℕ} :
    ∀ {ts : List (ℕ × ℕ)}, allMixedSepFrom srcSeps pow256BST t ts = true →
      ∀ t' ∈ ts, t.1 = t'.1 ∧ sepBit (srcSeps.getD t.1 .empty) t.2 t'.2 = true
  | [], _, _, ht => nomatch ht
  | t' :: rts, h, z, hz => by
      dsimp only [allMixedSepFrom] at h
      cases h1 : mixedTermPairSep srcSeps pow256BST t t'
      · rw [h1] at h; simp at h
      · rw [h1] at h
        simp only [↓reduceIte] at h
        rcases List.mem_cons.mp hz with rfl | htl
        · exact mixedTermPairSep_sound h1
        · exact allMixedSepFrom_sound h z htl

private theorem lt_length_of_lt_getD_zero :
    ∀ {xs : List ℕ} {s i : ℕ}, i < xs.getD s 0 → s < xs.length
  | [], _, _, h => by simp [List.getD] at h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: rxs, s + 1, _, h =>
      Nat.succ_lt_succ (lt_length_of_lt_getD_zero (xs := rxs) (by simpa using h))

private theorem checkMixedRowIntra_sound {srcCounts : List ℕ} {srcSizes : List (BST ℕ)}
    {srcSeps : List (BST (BST ℕ))} :
    ∀ {r : List (ℕ × ℕ)} {acc calcSz : ℕ},
      checkMixedRowIntra srcCounts srcSizes srcSeps pow256BST r acc = some calcSz →
      (∀ t ∈ r, t.1 < srcCounts.length ∧ t.2 < srcCounts.getD t.1 0) ∧
      r.Pairwise (fun t1 t2 =>
        t1.1 = t2.1 ∧ sepBit (srcSeps.getD t1.1 .empty) t1.2 t2.2 = true) ∧
      calcSz = acc + (r.map (fun t => (srcSizes.getD t.1 .empty).getD 0 t.2)).sum
  | [], _, _, h => by simp [checkMixedRowIntra] at h
  | [(s, i)], acc, calcSz, h => by
      dsimp only [checkMixedRowIntra] at h
      rw [listGetD_eq_getD] at h
      cases hlt : Nat.ble (Nat.add i 1) (srcCounts.getD s 0)
      · rw [hlt] at h; simp at h
      · rw [hlt] at h
        simp only [↓reduceIte, listGetD_eq_getD, nat_add_eq, Option.some.injEq] at h
        have hiLt : i < srcCounts.getD s 0 := by simpa [nat_ble_eq_true, nat_add_eq] using hlt
        have hsLt : s < srcCounts.length := lt_length_of_lt_getD_zero hiLt
        refine ⟨fun t ht => ?_, List.pairwise_singleton _ _, ?_⟩
        · rcases List.mem_singleton.mp ht with rfl; exact ⟨hsLt, hiLt⟩
        · simp [← h]
  | (s1, i1) :: (s2, i2) :: rest, acc, calcSz, h => by
      dsimp only [checkMixedRowIntra] at h
      rw [listGetD_eq_getD] at h
      set ordOk := if Nat.beq s1 s2 then Nat.ble (Nat.add i1 1) i2 else Nat.ble (Nat.add s1 1) s2
      cases hhd : Bool.and (Nat.ble (Nat.add i1 1) (srcCounts.getD s1 0))
          (Bool.and ordOk (allMixedSepFrom srcSeps pow256BST (s1, i1) ((s2, i2) :: rest)))
      · rw [hhd] at h; simp at h
      · rw [hhd] at h
        simp only [↓reduceIte, listGetD_eq_getD, nat_add_eq] at h
        simp only [Bool.and_eq_true, nat_ble_eq_true, nat_add_eq] at hhd
        rcases hhd with ⟨hi1Lt, _, hAllSep⟩
        have hs1Lt : s1 < srcCounts.length := lt_length_of_lt_getD_zero hi1Lt
        rcases checkMixedRowIntra_sound h with ⟨hTailBnd, hTailPair, hCalc⟩
        refine ⟨fun t ht => ?_, List.pairwise_cons.mpr ⟨allMixedSepFrom_sound hAllSep, hTailPair⟩, ?_⟩
        · rcases List.mem_cons.mp ht with rfl | htl
          · exact ⟨hs1Lt, hi1Lt⟩
          · exact hTailBnd t htl
        · rw [hCalc]
          simp only [List.map_cons, List.sum_cons]
          omega

private theorem checkMixedCross_sound {srcSeps : List (BST (BST ℕ))}
    {ru rv : List (ℕ × ℕ)}
    (h : checkMixedCross srcSeps pow256BST ru rv = true) :
    ∀ t1 ∈ ru, ∀ t2 ∈ rv,
      t1.1 = t2.1 ∧ sepBit (srcSeps.getD t1.1 .empty) t1.2 t2.2 = true := by
  unfold checkMixedCross at h
  induction ru with
  | nil => intro _ ht1; nomatch ht1
  | cons t rts ih =>
      intro t1 ht1 t2 ht2
      unfold checkMixedCross.go at h
      cases h1 : allMixedSepFrom srcSeps pow256BST t rv
      · rw [h1] at h; simp at h
      · rw [h1] at h
        simp only [↓reduceIte] at h
        rcases List.mem_cons.mp ht1 with rfl | htl
        · exact allMixedSepFrom_sound h1 t2 ht2
        · exact ih h t1 htl t2 ht2

private theorem checkMixedRowsAndSizes_sound {srcCounts : List ℕ} {srcSizes : List (BST ℕ)}
    {srcSeps : List (BST (BST ℕ))} :
    ∀ (rrs : List (List (ℕ × ℕ))) (rszs : List ℕ) (u0 : ℕ)
      (acc : List (ℕ × List (ℕ × ℕ))) (rowsBST : BST (List (ℕ × ℕ))),
      checkMixedRowsAndSizes srcCounts srcSizes srcSeps pow256BST rrs rszs u0 acc = some rowsBST →
      rrs.length = rszs.length ∧
      rowsBST = BST.ofSorted (acc.reverse ++
        (List.range rrs.length).map (fun k => (u0 + k, rrs.getD k []))) ∧
      ∀ k < rrs.length,
        checkMixedRowIntra srcCounts srcSizes srcSeps pow256BST (rrs.getD k []) 0 =
          some (rszs.getD k 0)
  | [], [], _, acc, rowsBST, h => by
      simp only [checkMixedRowsAndSizes, revList_eq, List.append_nil, Option.some.injEq] at h
      refine ⟨rfl, ?_, fun _ hk => nomatch hk⟩
      simpa using h.symm
  | [], _ :: _, _, _, _, h => by simp [checkMixedRowsAndSizes] at h
  | _ :: _, [], _, _, _, h => by simp [checkMixedRowsAndSizes] at h
  | r :: rrs, sz :: rszs, u0, acc, rowsBST, h => by
      dsimp only [checkMixedRowsAndSizes] at h
      cases hIntra : checkMixedRowIntra srcCounts srcSizes srcSeps pow256BST r 0 with
      | none => rw [hIntra] at h; simp at h
      | some calcSz =>
          rw [hIntra] at h
          dsimp only at h
          cases hEq : Nat.beq calcSz sz
          · rw [hEq] at h; simp at h
          · rw [hEq] at h
            simp only [↓reduceIte, nat_add_eq] at h
            have hSzEq : calcSz = sz := (nat_beq_eq_true _ _).mp hEq
            subst hSzEq
            rcases checkMixedRowsAndSizes_sound rrs rszs (u0 + 1) ((u0, r) :: acc) rowsBST h with
              ⟨hLenEq, hBST, hTail⟩
            refine ⟨by simp [hLenEq], ?_, fun k hk => ?_⟩
            · rw [hBST]
              congr 1
              rw [List.reverse_cons, List.append_assoc]
              congr 1
              rw [List.length_cons, List.range_succ_eq_map]
              simp only [List.map_cons, List.getD_cons_zero, Nat.add_zero, List.singleton_append,
                List.cons.injEq, true_and, List.map_map]
              apply List.map_congr_left
              intro i _
              simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 i]
            · cases k with
              | zero => simpa using hIntra
              | succ k' => exact hTail k' (Nat.lt_of_succ_lt_succ hk)

private theorem checkMixedUpper_sound (nG : ℕ) (srcSeps : List (BST (BST ℕ)))
    (rowsBST : BST (List (ℕ × ℕ))) (sepUpperPacked : BST ℕ) :
    ∀ (k u : ℕ), checkMixedUpper nG srcSeps pow256BST rowsBST sepUpperPacked k u = true →
      ∀ u', u ≤ u' → u' < min nG (u + k) →
        ∀ v ∈ decodeU16 (sepUpperPacked.getD 0 u'),
          v < nG ∧ checkMixedCross srcSeps pow256BST (rowsBST.getD [] u') (rowsBST.getD [] v) = true
  | 0, _, _, _, _, hu2 => by omega
  | k + 1, u, h, u', hu1, hu2 => by
      dsimp only [checkMixedUpper] at h
      have huLtNG : u < nG := by omega
      have hbleF : Nat.ble nG u = false := (nat_ble_eq_false nG u).mpr huLtNG
      rw [hbleF] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hUnp : unpackU16Opt (sepUpperPacked.getD 0 u) with
      | none => rw [hUnp] at h; simp at h
      | some vs =>
          rw [hUnp] at h
          dsimp only at h
          cases hAsc : Bool.not (Bool.and (isStrictAsc vs (Nat.add u 1)) (allLtBound nG vs))
          · rw [hAsc] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            simp only [Bool.not_eq_false', Bool.and_eq_true] at hAsc
            have hVsSound : ∀ {l : List ℕ},
                checkMixedUpper.checkVs srcSeps pow256BST rowsBST (rowsBST.getD [] u) l = true →
                ∀ v ∈ l, checkMixedCross srcSeps pow256BST
                  (rowsBST.getD [] u) (rowsBST.getD [] v) = true := by
              intro l hl v hv
              induction l with
              | nil => nomatch hv
              | cons hd tl ih =>
                  unfold checkMixedUpper.checkVs at hl
                  cases hc : checkMixedCross srcSeps pow256BST
                      (rowsBST.getD [] u) (rowsBST.getD [] hd)
                  · rw [hc] at hl; simp at hl
                  · rw [hc] at hl
                    simp only [↓reduceIte] at hl
                    rcases List.mem_cons.mp hv with rfl | htl
                    · exact hc
                    · exact ih hl htl
            cases hChk : checkMixedUpper.checkVs srcSeps pow256BST rowsBST (rowsBST.getD [] u) vs
            · rw [hChk] at h; simp at h
            · rw [hChk] at h
              simp only [↓reduceIte, nat_add_eq] at h
              rcases Nat.eq_or_lt_of_le hu1 with rfl | huGt
              · intro v hvDec
                rw [← unpackU16Opt_eq_some hUnp] at hvDec
                exact ⟨allLtBound_spec hAsc.2 v hvDec, hVsSound hChk v hvDec⟩
              · exact checkMixedUpper_sound nG srcSeps rowsBST sepUpperPacked k (u + 1) h u'
                  huGt (by omega)
          · rw [hAsc] at h; simp at h

theorem validShape_of_mixed {d nG : ℕ} {srcCounts : List ℕ} {srcSizes : List (BST ℕ)}
    {srcSeps : List (BST (BST ℕ))} {rows : List (List (ℕ × ℕ))} {sizes : List ℕ}
    {sizesBST sepUpperPacked : BST ℕ} {sepByA : BST (BST ℕ)}
    (hnG : nG ≤ 16383)
    (hSrcs : ∀ s < srcCounts.length,
      ValidShape d (srcCounts.getD s 0) (srcSizes.getD s .empty) (srcSeps.getD s .empty))
    (hOk : checkMixedShape nG srcCounts srcSizes srcSeps rows sizes sepUpperPacked sepByA = true)
    (hSz : checkListMatchesBST sizes sizesBST 0 = true) :
    ValidShape d nG sizesBST sepByA := by
  classical
  unfold checkMixedShape at hOk
  simp only [seqBST_eq] at hOk
  cases hGuard : Bool.not (Bool.and (Nat.beq (lenList rows 0) nG)
      (Bool.and (Nat.beq (lenList srcCounts 0) (lenList srcSizes 0))
        (Nat.beq (lenList srcCounts 0) (lenList srcSeps 0))))
  · rw [hGuard] at hOk
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    simp only [Bool.not_eq_false', Bool.and_eq_true, nat_beq_eq_true, lenList_eq,
      Nat.add_zero] at hGuard
    rcases hGuard with ⟨hRowsLen, _, _⟩
    cases hRS : checkMixedRowsAndSizes srcCounts srcSizes srcSeps pow256BST rows sizes 0 [] with
    | none => rw [hRS] at hOk; simp at hOk
    | some rowsBST =>
        rw [hRS] at hOk
        simp only [Bool.and_eq_true] at hOk
        rcases hOk with ⟨hUpOk, hSymmOk⟩
        rcases checkMixedRowsAndSizes_sound rows sizes 0 [] rowsBST hRS with
          ⟨hSizesLen, hBSTDef, hRowSpec⟩
        simp only [List.reverse_nil, List.nil_append, Nat.zero_add, hRowsLen] at hBSTDef
        have hRowsGet : ∀ u < nG, rowsBST.getD [] u = rows.getD u [] := by
          intro u hu
          rw [hBSTDef]
          have hPair : ((List.range nG).map (fun k => (k, rows.getD k []))).Pairwise
              (fun p q => p.1 < q.1) := by
            rw [List.pairwise_map]; exact List.pairwise_lt_range
          have hPLen : ((List.range nG).map (fun k => (k, rows.getD k []))).length ≤ 16383 := by
            simp [hnG]
          rw [BST.getD_ofSorted _ hPair hPLen [] u]
          exact assocGetD_eq_of_mem hPair []
            (List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩)
        let srcW (s : ℕ) : ℕ → Finset (Fin d → Fin 7) :=
          if hs : s < srcCounts.length then Classical.choose (hSrcs s hs) else fun _ => ∅
        have hSrcWSpec : ∀ s (hs : s < srcCounts.length),
            (∀ i < srcCounts.getD s 0, ∀ f ∈ srcW s i, ∀ g ∈ srcW s i, f ≠ g →
              WordSeparated (SimpleGraph.cycleGraph 7) f g) ∧
            (∀ i < srcCounts.getD s 0, (srcW s i).card = (srcSizes.getD s .empty).getD 0 i) ∧
            (∀ i < srcCounts.getD s 0, ∀ j < srcCounts.getD s 0,
              sepBit (srcSeps.getD s .empty) i j = true →
              ∀ f ∈ srcW s i, ∀ g ∈ srcW s j, WordSeparated (SimpleGraph.cycleGraph 7) f g) := by
          intro s hs
          have hEq : srcW s = Classical.choose (hSrcs s hs) := by
            simp only [srcW, hs, ↓reduceDIte]
          rw [hEq]
          exact Classical.choose_spec (hSrcs s hs)
        let termW (t : ℕ × ℕ) : Finset (Fin d → Fin 7) := srcW t.1 t.2
        let words (u : ℕ) : Finset (Fin d → Fin 7) := unionTerms termW (rows.getD u [])
        have hTermSep : ∀ {t1 t2 : ℕ × ℕ},
            t1.1 < srcCounts.length → t1.2 < srcCounts.getD t1.1 0 →
            t2.2 < srcCounts.getD t2.1 0 →
            t1.1 = t2.1 ∧ sepBit (srcSeps.getD t1.1 .empty) t1.2 t2.2 = true →
            ∀ f ∈ termW t1, ∀ g ∈ termW t2, WordSeparated (SimpleGraph.cycleGraph 7) f g := by
          rintro ⟨s1, i1⟩ ⟨s2, i2⟩ hs1 hi1 hi2 ⟨hEqS, hSep⟩
          dsimp only at hs1 hi1 hi2 hEqS hSep
          subst hEqS
          exact (hSrcWSpec s1 hs1).2.2 i1 hi1 i2 hi2 hSep
        refine ⟨words, ?_, ?_, ?_⟩
        · intro u hu
          have huR : u < rows.length := by omega
          rcases checkMixedRowIntra_sound (hRowSpec u huR) with ⟨hBnd, hPair, _⟩
          refine unionTerms_intra_sep ?_ ?_
          · intro t ht
            rcases hBnd t ht with ⟨hs, hi⟩
            exact (hSrcWSpec t.1 hs).1 t.2 hi
          · exact List.Pairwise.imp_of_mem
              (fun {t1 t2} ht1 ht2 h12 =>
                hTermSep (hBnd t1 ht1).1 (hBnd t1 ht1).2 (hBnd t2 ht2).2 h12) hPair
        · intro u hu
          have huR : u < rows.length := by omega
          have huS : u < sizes.length := by omega
          rcases checkMixedRowIntra_sound (hRowSpec u huR) with ⟨hBnd, hPair, hCalc⟩
          rw [Nat.zero_add] at hCalc
          have hPairSep := List.Pairwise.imp_of_mem
            (fun {t1 t2} ht1 ht2 h12 =>
              hTermSep (hBnd t1 ht1).1 (hBnd t1 ht1).2 (hBnd t2 ht2).2 h12) hPair
          dsimp only [words]
          rw [unionTerms_card (G := SimpleGraph.cycleGraph 7) hPairSep]
          have hMapEq : (rows.getD u []).map (fun t => (termW t).card) =
              (rows.getD u []).map (fun t => (srcSizes.getD t.1 .empty).getD 0 t.2) := by
            apply List.map_congr_left
            intro t ht
            rcases hBnd t ht with ⟨hs, hi⟩
            exact (hSrcWSpec t.1 hs).2.1 t.2 hi
          rw [hMapEq, ← hCalc]
          have hMatch := checkListMatchesBST_sound sizes sizesBST 0 u hSz huS
          rw [Nat.zero_add] at hMatch
          exact hMatch.symm
        · have hSymmAll : ∀ u < nG, SymmRowOK nG sepUpperPacked sepByA u := by
            intro u hu
            exact checkBandsMatchUpperRange_sound hSymmOk u (Nat.zero_le u)
              (by simpa using hu)
          refine sepByA_sound_of_upper_and_symm hSymmAll ?_
          intro u hu v hvDec
          rcases checkMixedUpper_sound nG srcSeps rowsBST sepUpperPacked nG 0 hUpOk u
              (Nat.zero_le u) (by simpa using hu) v hvDec with ⟨hvLt, hCross⟩
          rw [hRowsGet u hu, hRowsGet v hvLt] at hCross
          have huR : u < rows.length := by omega
          have hvR : v < rows.length := by omega
          have hBndU := (checkMixedRowIntra_sound (hRowSpec u huR)).1
          have hBndV := (checkMixedRowIntra_sound (hRowSpec v hvR)).1
          exact unionTerms_cross_sep (fun t1 ht1 t2 ht2 =>
            hTermSep (hBndU t1 ht1).1 (hBndU t1 ht1).2 (hBndV t2 ht2).2
              (checkMixedCross_sound hCross t1 ht1 t2 ht2))
  · rw [hGuard] at hOk; simp at hOk

/-! ## 5. Product Shape Soundness (Direct Small Products & Chunked/Tiled Products) -/

/-- Product term word set `(wordsL a ×ˢ wordsR b)` mapped via `concatWords` and `castWord hd`
onto `Fin d → Fin 7`. -/
def prodPairWords {dL dR d : ℕ} (hd : dL + dR = d)
    (wordsL : ℕ → Finset (Fin dL → Fin 7))
    (wordsR : ℕ → Finset (Fin dR → Fin 7)) (p : ℕ × ℕ) :
    Finset (Fin d → Fin 7) :=
  ((wordsL p.1) ×ˢ (wordsR p.2)).map
    ⟨fun uv => castWord hd (concatWords uv.1 uv.2),
     (castWord_injective hd).comp concatWords_injective⟩

theorem prodPairWords_card {dL dR d : ℕ} (hd : dL + dR = d)
    (wordsL : ℕ → Finset (Fin dL → Fin 7))
    (wordsR : ℕ → Finset (Fin dR → Fin 7)) (p : ℕ × ℕ) :
    (prodPairWords hd wordsL wordsR p).card = (wordsL p.1).card * (wordsR p.2).card := by
  simp [prodPairWords]

theorem prodPairWords_intra_sep {dL dR d : ℕ} (hd : dL + dR = d)
    {wordsL : ℕ → Finset (Fin dL → Fin 7)}
    {wordsR : ℕ → Finset (Fin dR → Fin 7)} {p : ℕ × ℕ}
    (hIntraL : ∀ f ∈ wordsL p.1, ∀ g ∈ wordsL p.1, f ≠ g →
      WordSeparated (SimpleGraph.cycleGraph 7) f g)
    (hIntraR : ∀ f ∈ wordsR p.2, ∀ g ∈ wordsR p.2, f ≠ g →
      WordSeparated (SimpleGraph.cycleGraph 7) f g) :
    ∀ f ∈ prodPairWords hd wordsL wordsR p,
    ∀ g ∈ prodPairWords hd wordsL wordsR p,
      f ≠ g → WordSeparated (SimpleGraph.cycleGraph 7) f g := by
  intro f hf g hg hne
  rcases Finset.mem_map.mp hf with ⟨⟨u₁, v₁⟩, hp₁, rfl⟩
  rcases Finset.mem_map.mp hg with ⟨⟨u₂, v₂⟩, hp₂, rfl⟩
  rcases Finset.mem_product.mp hp₁ with ⟨hu₁, hv₁⟩
  rcases Finset.mem_product.mp hp₂ with ⟨hu₂, hv₂⟩
  by_cases hu : u₁ = u₂
  · have hv : v₁ ≠ v₂ := by
      intro hvEq
      apply hne
      dsimp only [Function.Embedding.coeFn_mk]
      rw [hu, hvEq]
    exact wordSeparated_castWord hd
      (wordSeparated_concatWords_right u₁ u₂ (hIntraR v₁ hv₁ v₂ hv₂ hv))
  · exact wordSeparated_castWord hd
      (wordSeparated_concatWords_left v₁ v₂ (hIntraL u₁ hu₁ u₂ hu₂ hu))

theorem prodPairWords_cross_sep {dL dR d : ℕ} (hd : dL + dR = d)
    {wordsL : ℕ → Finset (Fin dL → Fin 7)}
    {wordsR : ℕ → Finset (Fin dR → Fin 7)} {p q : ℕ × ℕ}
    (hSep : (∀ u₁ ∈ wordsL p.1, ∀ u₂ ∈ wordsL q.1,
              WordSeparated (SimpleGraph.cycleGraph 7) u₁ u₂) ∨
            (∀ v₁ ∈ wordsR p.2, ∀ v₂ ∈ wordsR q.2,
              WordSeparated (SimpleGraph.cycleGraph 7) v₁ v₂)) :
    ∀ f ∈ prodPairWords hd wordsL wordsR p,
    ∀ g ∈ prodPairWords hd wordsL wordsR q,
      WordSeparated (SimpleGraph.cycleGraph 7) f g := by
  intro f hf g hg
  rcases Finset.mem_map.mp hf with ⟨⟨u₁, v₁⟩, hp, rfl⟩
  rcases Finset.mem_map.mp hg with ⟨⟨u₂, v₂⟩, hq, rfl⟩
  rcases Finset.mem_product.mp hp with ⟨hu₁, hv₁⟩
  rcases Finset.mem_product.mp hq with ⟨hu₂, hv₂⟩
  rcases hSep with hL | hR
  · exact wordSeparated_castWord hd (wordSeparated_concatWords_left v₁ v₂ (hL u₁ hu₁ u₂ hu₂))
  · exact wordSeparated_castWord hd (wordSeparated_concatWords_right u₁ u₂ (hR v₁ hv₁ v₂ hv₂))

private theorem evalProdRowSize_eq (sizesL sizesR : BST ℕ) :
    ∀ (row : List (ℕ × ℕ)) (acc : ℕ),
      evalProdRowSize sizesL sizesR row acc =
        acc + (row.map (fun p => sizesL.getD 0 p.1 * sizesR.getD 0 p.2)).sum
  | [], acc => by rw [evalProdRowSize_nil]; simp
  | (a, b) :: rest, acc => by
      rw [evalProdRowSize_cons, forceNat_eq, evalProdRowSize_eq sizesL sizesR rest]
      simp only [nat_add_eq, nat_mul_eq, List.map_cons, List.sum_cons]
      omega

/-- Row-level cardinality and bound invariant verified by `checkProductSizesRange`. -/
def ProdRowSizeOK (nL nR : ℕ) (sizesL sizesR sizesG rowsPacked : BST ℕ) (u : ℕ) : Prop :=
  let row := unpackPairsFO (rowsPacked.getD 0 u)
  row.Nodup ∧
  (∀ p ∈ row, p.1 < nL ∧ p.2 < nR) ∧
  sizesG.getD 0 u = (row.map (fun p => sizesL.getD 0 p.1 * sizesR.getD 0 p.2)).sum

private def ProdSizeInv (nL nR uLo uEnd : ℕ) (sizesL sizesR sizesG rowsPacked : BST ℕ) :
    ProdSizeState → Prop
  | .ok => ∀ u, uLo ≤ u → u < uEnd → ProdRowSizeOK nL nR sizesL sizesR sizesG rowsPacked u
  | .fail => True
  | .cont cur =>
      uLo ≤ cur ∧
      ∀ u, uLo ≤ u → u < min cur uEnd → ProdRowSizeOK nL nR sizesL sizesR sizesG rowsPacked u

private theorem prodSizeStep_inv (nL nR uLo uEnd : ℕ)
    (sizesL sizesR sizesG rowsPacked : BST ℕ) (st : ProdSizeState)
    (hst : ProdSizeInv nL nR uLo uEnd sizesL sizesR sizesG rowsPacked st) :
    ProdSizeInv nL nR uLo uEnd sizesL sizesR sizesG rowsPacked
      (prodSizeStep nL nR uEnd sizesL sizesR sizesG rowsPacked st) := by
  cases st with
  | ok => exact hst
  | fail => exact trivial
  | cont cur =>
      rcases hst with ⟨hLo, hPrev⟩
      dsimp only [prodSizeStep]
      cases hDone : Nat.ble uEnd cur
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hltEnd : cur < uEnd := (nat_ble_eq_false uEnd cur).mp hDone
        set row := unpackPairsFO (rowsPacked.getD 0 cur)
        cases hBad : Bool.or row.isEmpty
            (Bool.or (Bool.not (isStrictPairs row)) (Bool.not (allPairsBound nL nR row)))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hBad
          rcases hBad with ⟨_, hStrict, hBnd⟩
          set calcSz := evalProdRowSize sizesL sizesR row 0
          cases hEq : Nat.beq calcSz (sizesG.getD 0 cur)
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact trivial
          · simp only [↓reduceIte, ProdSizeInv, nat_add_eq]
            have hSzEq : calcSz = sizesG.getD 0 cur := (nat_beq_eq_true _ _).mp hEq
            have hCurOK : ProdRowSizeOK nL nR sizesL sizesR sizesG rowsPacked cur := by
              refine ⟨isStrictPairs_nodup hStrict, allPairsBound_spec hBnd, ?_⟩
              rw [← hSzEq]
              dsimp only [calcSz]
              rw [evalProdRowSize_eq, Nat.zero_add]
            refine ⟨by omega, fun u hu1 hu2 => ?_⟩
            rcases Nat.eq_or_lt_of_le (show u ≤ cur by omega) with rfl | huLt
            · exact hCurOK
            · exact hPrev u hu1 (lt_min huLt (by omega))
        · simp only [↓reduceIte]; exact trivial
      · simp only [↓reduceIte, ProdSizeInv]
        have hge : uEnd ≤ cur := Nat.le_of_ble_eq_true hDone
        intro u hu1 hu2
        exact hPrev u hu1 (lt_min (lt_of_lt_of_le hu2 hge) hu2)

theorem checkProductSizesRange_sound {nL nR nG uLo uCnt : ℕ}
    {sizesL sizesR sizesG rowsPacked : BST ℕ}
    (h : checkProductSizesRange nL nR nG uLo uCnt sizesL sizesR sizesG rowsPacked = true) :
    ∀ u, uLo ≤ u → u < min nG (uLo + uCnt) →
      ProdRowSizeOK nL nR sizesL sizesR sizesG rowsPacked u := by
  rw [← capRangeEnd_eq_min nG uLo uCnt]
  exact iterateBLoop_of_isOk ProdSizeState.isOk
    (ProdSizeInv nL nR uLo (capRangeEnd nG uLo uCnt) sizesL sizesR sizesG rowsPacked)
    bLoop13 (.cont uLo) h
    ⟨le_refl _, fun u hu1 hu2 => by omega⟩
    (prodSizeStep_inv nL nR uLo (capRangeEnd nG uLo uCnt) sizesL sizesR sizesG rowsPacked)
    (fun st hInv hOk => by
      cases st with
      | ok => exact hInv
      | fail => simp [ProdSizeState.isOk] at hOk
      | cont _ => simp [ProdSizeState.isOk] at hOk)


theorem checkProductSizesBatch_sound {nL nR nG : ℕ}
    {sizesL sizesR sizesG rowsPacked : BST ℕ} :
    ∀ {chunks : List (ℕ × ℕ)},
      checkProductSizesBatch nL nR nG sizesL sizesR sizesG rowsPacked chunks = true →
      ∀ c ∈ chunks, ∀ u, c.1 ≤ u → u < min nG (c.1 + c.2) →
        ProdRowSizeOK nL nR sizesL sizesR sizesG rowsPacked u
  | [], _, _, hc, _, _, _ => nomatch hc
  | (uLo, uCnt) :: rest, h, c, hc, u, hu1, hu2 => by
      dsimp only [checkProductSizesBatch] at h
      cases h1 : checkProductSizesRange nL nR nG uLo uCnt sizesL sizesR sizesG rowsPacked
      · rw [h1] at h; simp at h
      · rw [h1] at h
        simp only [bcond_eq_ite, ↓reduceIte] at h
        rcases List.mem_cons.mp hc with rfl | htl
        · exact checkProductSizesRange_sound h1 u hu1 hu2
        · exact checkProductSizesBatch_sound h c htl u hu1 hu2


theorem checkBandsMatchUpperBatch_sound {nG : ℕ} {sepUpperPacked : BST ℕ}
    {sepByA : BST (BST ℕ)} :
    ∀ {chunks : List (ℕ × ℕ)},
      checkBandsMatchUpperBatch nG sepUpperPacked sepByA chunks = true →
      ∀ c ∈ chunks, ∀ u, c.1 ≤ u → u < min nG (c.1 + c.2) →
        SymmRowOK nG sepUpperPacked sepByA u
  | [], _, _, hc, _, _, _ => nomatch hc
  | (uLo, uCnt) :: rest, h, c, hc, u, hu1, hu2 => by
      dsimp only [checkBandsMatchUpperBatch] at h
      cases h1 : checkBandsMatchUpperRange nG uLo uCnt sepUpperPacked sepByA
      · rw [h1] at h; simp at h
      · rw [h1] at h
        simp only [bcond_eq_ite, ↓reduceIte] at h
        rcases List.mem_cons.mp hc with rfl | htl
        · exact checkBandsMatchUpperRange_sound h1 u hu1 hu2
        · exact checkBandsMatchUpperBatch_sound h c htl u hu1 hu2

theorem checkLowerSymmBatch_sound {nG : ℕ} {sepByA : BST (BST ℕ)} :
    ∀ {chunks : List (ℕ × ℕ)},
      checkLowerSymmBatch nG sepByA chunks = true →
      ∀ c ∈ chunks, ∀ u, c.1 ≤ u → u < min nG (c.1 + c.2) →
        LowerSymmRowOK sepByA u
  | [], _, _, hc, _, _, _ => nomatch hc
  | (uLo, uCnt) :: rest, h, c, hc, u, hu1, hu2 => by
      dsimp only [checkLowerSymmBatch] at h
      cases h1 : checkLowerSymmRange nG uLo uCnt sepByA
      · rw [h1] at h; simp at h
      · rw [h1] at h
        simp only [bcond_eq_ite, ↓reduceIte] at h
        rcases List.mem_cons.mp hc with rfl | htl
        · exact checkLowerSymmRange_sound h1 u hu1 hu2
        · exact checkLowerSymmBatch_sound h c htl u hu1 hu2

/-! ### 5a. Direct Small-Product Soundness -/

private theorem allProdSepFrom_sound {sepLByA sepRByA : BST (BST ℕ)} {t : ℕ × ℕ} :
    ∀ {ts : List (ℕ × ℕ)}, allProdSepFrom sepLByA sepRByA pow256BST t ts = true →
      ∀ t' ∈ ts, sepBit sepLByA t.1 t'.1 = true ∨ sepBit sepRByA t.2 t'.2 = true
  | [], _, _, ht => nomatch ht
  | t' :: rts, h, z, hz => by
      dsimp only [allProdSepFrom] at h
      cases h1 : prodTermPairSep sepLByA sepRByA pow256BST t t'
      · rw [h1] at h; simp at h
      · rw [h1] at h
        simp only [↓reduceIte] at h
        rcases List.mem_cons.mp hz with rfl | htl
        · unfold prodTermPairSep at h1
          simpa [Bool.or_eq_true, sepBitFast_eq_sepBit] using h1
        · exact allProdSepFrom_sound h z htl

private theorem checkProdRowIntraDirect_sound {sepLByA sepRByA : BST (BST ℕ)} :
    ∀ {r : List (ℕ × ℕ)}, checkProdRowIntraDirect sepLByA sepRByA pow256BST r = true →
      r.Pairwise (fun p q => sepBit sepLByA p.1 q.1 = true ∨ sepBit sepRByA p.2 q.2 = true)
  | [], _ => List.Pairwise.nil
  | t :: rest, h => by
      dsimp only [checkProdRowIntraDirect] at h
      cases h1 : allProdSepFrom sepLByA sepRByA pow256BST t rest
      · rw [h1] at h; simp at h
      · rw [h1] at h
        simp only [↓reduceIte] at h
        exact List.pairwise_cons.mpr ⟨allProdSepFrom_sound h1, checkProdRowIntraDirect_sound h⟩

private theorem checkProdCrossDirect_sound {sepLByA sepRByA : BST (BST ℕ)}
    {ru rv : List (ℕ × ℕ)}
    (h : checkProdCrossDirect sepLByA sepRByA pow256BST ru rv = true) :
    ∀ p ∈ ru, ∀ q ∈ rv, sepBit sepLByA p.1 q.1 = true ∨ sepBit sepRByA p.2 q.2 = true := by
  unfold checkProdCrossDirect at h
  induction ru with
  | nil => intro _ hp; nomatch hp
  | cons t rts ih =>
      intro p hp q hq
      unfold checkProdCrossDirect.go at h
      cases h1 : allProdSepFrom sepLByA sepRByA pow256BST t rv
      · rw [h1] at h; simp at h
      · rw [h1] at h
        simp only [↓reduceIte] at h
        rcases List.mem_cons.mp hp with rfl | htl
        · exact allProdSepFrom_sound h1 q hq
        · exact ih h p htl q hq

def DirectProdRowOK (nG : ℕ) (sepLByA sepRByA : BST (BST ℕ))
    (rowsPacked sepUpperPacked : BST ℕ) (u : ℕ) : Prop :=
  (unpackPairsFO (rowsPacked.getD 0 u)).Pairwise
    (fun p q => sepBit sepLByA p.1 q.1 = true ∨ sepBit sepRByA p.2 q.2 = true) ∧
  ∀ v ∈ decodeU16 (sepUpperPacked.getD 0 u),
    v < nG ∧
    ∀ p ∈ unpackPairsFO (rowsPacked.getD 0 u),
    ∀ q ∈ unpackPairsFO (rowsPacked.getD 0 v),
      sepBit sepLByA p.1 q.1 = true ∨ sepBit sepRByA p.2 q.2 = true

private def DirectProdInv (nG uLo uEnd : ℕ) (sepLByA sepRByA : BST (BST ℕ))
    (rowsPacked sepUpperPacked : BST ℕ) : DirectProdState → Prop
  | .ok => ∀ u, uLo ≤ u → u < uEnd →
      DirectProdRowOK nG sepLByA sepRByA rowsPacked sepUpperPacked u
  | .fail => True
  | .cont cur =>
      uLo ≤ cur ∧
      ∀ u, uLo ≤ u → u < min cur uEnd →
        DirectProdRowOK nG sepLByA sepRByA rowsPacked sepUpperPacked u

private theorem directProdStep_inv (nG uLo uEnd : ℕ) (sepLByA sepRByA : BST (BST ℕ))
    (rowsPacked sepUpperPacked : BST ℕ) (st : DirectProdState)
    (hst : DirectProdInv nG uLo uEnd sepLByA sepRByA rowsPacked sepUpperPacked st) :
    DirectProdInv nG uLo uEnd sepLByA sepRByA rowsPacked sepUpperPacked
      (directProdStep nG uEnd sepLByA sepRByA pow256BST rowsPacked sepUpperPacked st) := by
  cases st with
  | ok => exact hst
  | fail => exact trivial
  | cont cur =>
      rcases hst with ⟨hLo, hPrev⟩
      dsimp only [directProdStep]
      cases hDone : Nat.ble uEnd cur
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hltEnd : cur < uEnd := (nat_ble_eq_false uEnd cur).mp hDone
        set ru := unpackPairsFO (rowsPacked.getD 0 cur)
        cases hIntra : Bool.not (checkProdRowIntraDirect sepLByA sepRByA pow256BST ru)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.not_eq_false'] at hIntra
          cases hUnp : unpackU16Opt (sepUpperPacked.getD 0 cur) with
          | none => exact trivial
          | some vs =>
              dsimp only
              cases hAsc : Bool.not (Bool.and (isStrictAsc vs (Nat.add cur 1)) (allLtBound nG vs))
              · simp only [Bool.false_eq_true, ↓reduceIte]
                simp only [Bool.not_eq_false', Bool.and_eq_true] at hAsc
                have hVsSound : ∀ {l : List ℕ},
                    directProdStep.checkVs sepLByA sepRByA pow256BST rowsPacked ru l = true →
                    ∀ v ∈ l, checkProdCrossDirect sepLByA sepRByA pow256BST
                      ru (unpackPairsFO (rowsPacked.getD 0 v)) = true := by
                  intro l hl v hv
                  induction l with
                  | nil => nomatch hv
                  | cons hd tl ih =>
                      unfold directProdStep.checkVs at hl
                      dsimp only at hl
                      cases hc : checkProdCrossDirect sepLByA sepRByA pow256BST
                          ru (unpackPairsFO (rowsPacked.getD 0 hd))
                      · rw [hc] at hl; simp at hl
                      · rw [hc] at hl
                        simp only [↓reduceIte] at hl
                        rcases List.mem_cons.mp hv with rfl | htl
                        · exact hc
                        · exact ih hl htl
                cases hChk : directProdStep.checkVs sepLByA sepRByA pow256BST rowsPacked ru vs
                · simp only [Bool.false_eq_true, ↓reduceIte]; exact trivial
                · simp only [↓reduceIte, DirectProdInv, nat_add_eq]
                  have hCurOK : DirectProdRowOK nG sepLByA sepRByA rowsPacked sepUpperPacked cur := by
                    refine ⟨checkProdRowIntraDirect_sound hIntra, fun v hvDec => ?_⟩
                    rw [← unpackU16Opt_eq_some hUnp] at hvDec
                    exact ⟨allLtBound_spec hAsc.2 v hvDec,
                      checkProdCrossDirect_sound (hVsSound hChk v hvDec)⟩
                  refine ⟨by omega, fun u hu1 hu2 => ?_⟩
                  rcases Nat.eq_or_lt_of_le (show u ≤ cur by omega) with rfl | huLt
                  · exact hCurOK
                  · exact hPrev u hu1 (lt_min huLt (by omega))
              · simp only [↓reduceIte]; exact trivial
        · simp only [↓reduceIte]; exact trivial
      · simp only [↓reduceIte, DirectProdInv]
        have hge : uEnd ≤ cur := Nat.le_of_ble_eq_true hDone
        intro u hu1 hu2
        exact hPrev u hu1 (lt_min (lt_of_lt_of_le hu2 hge) hu2)

theorem checkDirectProductRange_sound {nG uLo uCnt : ℕ}
    {sepLByA sepRByA : BST (BST ℕ)} {rowsPacked sepUpperPacked : BST ℕ}
    (h : checkDirectProductRange nG uLo uCnt sepLByA sepRByA rowsPacked sepUpperPacked = true) :
    ∀ u, uLo ≤ u → u < min nG (uLo + uCnt) →
      DirectProdRowOK nG sepLByA sepRByA rowsPacked sepUpperPacked u := by
  unfold checkDirectProductRange at h
  simp only [seqBST_eq] at h
  rw [← capRangeEnd_eq_min nG uLo uCnt]
  exact iterateBLoop_of_isOk DirectProdState.isOk
    (DirectProdInv nG uLo (capRangeEnd nG uLo uCnt) sepLByA sepRByA rowsPacked sepUpperPacked)
    bLoop11 (.cont uLo) h
    ⟨le_refl _, fun u hu1 hu2 => by omega⟩
    (directProdStep_inv nG uLo (capRangeEnd nG uLo uCnt) sepLByA sepRByA rowsPacked sepUpperPacked)
    (fun st hInv hOk => by
      cases st with
      | ok => exact hInv
      | fail => simp [DirectProdState.isOk] at hOk
      | cont _ => simp [DirectProdState.isOk] at hOk)

/-- Core builder assembling `ValidShape d nG sizesG sepGByA` once per-row sizes/bounds,
per-row pairwise separation, upper-triangular cross-row separation, and `SymmRowOK` hold. -/
theorem validShape_of_product_core {dL dR d nL nR nG : ℕ}
    {sizesL sizesR sizesG rowsPacked sepUpperPacked : BST ℕ}
    {sepLByA sepRByA sepGByA : BST (BST ℕ)}
    (hd : dL + dR = d)
    (hL : ValidShape dL nL sizesL sepLByA)
    (hR : ValidShape dR nR sizesR sepRByA)
    (hSizes : ∀ u < nG, ProdRowSizeOK nL nR sizesL sizesR sizesG rowsPacked u)
    (hSymm : ∀ u < nG, SymmRowOK nG sepUpperPacked sepGByA u)
    (hIntraPair : ∀ u < nG,
      (unpackPairsFO (rowsPacked.getD 0 u)).Pairwise
        (fun p q => sepBit sepLByA p.1 q.1 = true ∨ sepBit sepRByA p.2 q.2 = true))
    (hUpperPair : ∀ u < nG, ∀ v ∈ decodeU16 (sepUpperPacked.getD 0 u),
      ∀ p ∈ unpackPairsFO (rowsPacked.getD 0 u),
      ∀ q ∈ unpackPairsFO (rowsPacked.getD 0 v),
        sepBit sepLByA p.1 q.1 = true ∨ sepBit sepRByA p.2 q.2 = true) :
    ValidShape d nG sizesG sepGByA := by
  rcases hL with ⟨wordsL, hIntraL, hCardL, hSepL⟩
  rcases hR with ⟨wordsR, hIntraR, hCardR, hSepR⟩
  let F := prodPairWords hd wordsL wordsR
  let words (u : ℕ) : Finset (Fin d → Fin 7) :=
    unionTerms F (unpackPairsFO (rowsPacked.getD 0 u))
  have hPairToWordSep : ∀ {p q : ℕ × ℕ},
      p.1 < nL ∧ p.2 < nR → q.1 < nL ∧ q.2 < nR →
      (sepBit sepLByA p.1 q.1 = true ∨ sepBit sepRByA p.2 q.2 = true) →
      ∀ f ∈ F p, ∀ g ∈ F q, WordSeparated (SimpleGraph.cycleGraph 7) f g := by
    intro p q hpB hqB hOr
    apply prodPairWords_cross_sep hd
    rcases hOr with hSL | hSR
    · exact Or.inl (hSepL p.1 hpB.1 q.1 hqB.1 hSL)
    · exact Or.inr (hSepR p.2 hpB.2 q.2 hqB.2 hSR)
  refine ⟨words, ?_, ?_, ?_⟩
  · intro u hu
    rcases hSizes u hu with ⟨_, hBnd, _⟩
    refine unionTerms_intra_sep ?_ ?_
    · intro p hp
      rcases hBnd p hp with ⟨ha, hb⟩
      exact prodPairWords_intra_sep hd (hIntraL p.1 ha) (hIntraR p.2 hb)
    · exact List.Pairwise.imp_of_mem
        (fun {p q} hp hq hpq => hPairToWordSep (hBnd p hp) (hBnd q hq) hpq)
        (hIntraPair u hu)
  · intro u hu
    rcases hSizes u hu with ⟨_, hBnd, hSzEq⟩
    have hPairSep := List.Pairwise.imp_of_mem
      (fun {p q} hp hq hpq => hPairToWordSep (hBnd p hp) (hBnd q hq) hpq)
      (hIntraPair u hu)
    dsimp only [words]
    rw [unionTerms_card (G := SimpleGraph.cycleGraph 7) hPairSep, hSzEq]
    congr 1
    apply List.map_congr_left
    intro p hp
    rcases hBnd p hp with ⟨ha, hb⟩
    dsimp only [F]
    rw [prodPairWords_card, hCardL p.1 ha, hCardR p.2 hb]
  · refine sepByA_sound_of_upper_and_symm hSymm ?_
    intro u hu v hvDec
    have hvLt : v < nG := ((hSymm u hu).1 v hvDec).2
    have hBndU := (hSizes u hu).2.1
    have hBndV := (hSizes v hvLt).2.1
    exact unionTerms_cross_sep (fun p hp q hq =>
      hPairToWordSep (hBndU p hp) (hBndV q hq) (hUpperPair u hu v hvDec p hp q hq))

theorem validShape_of_directProduct {dL dR d nL nR nG : ℕ}
    {sizesL sizesR sizesG rowsPacked sepUpperPacked : BST ℕ}
    {sepLByA sepRByA sepGByA : BST (BST ℕ)}
    (hd : dL + dR = d)
    (hL : ValidShape dL nL sizesL sepLByA)
    (hR : ValidShape dR nR sizesR sepRByA)
    (hOk : checkDirectProductShape nL nR nG sizesL sizesR sizesG sepLByA sepRByA
      rowsPacked sepUpperPacked sepGByA = true) :
    ValidShape d nG sizesG sepGByA := by
  unfold checkDirectProductShape at hOk
  simp only [Bool.and_eq_true] at hOk
  rcases hOk with ⟨hSzOk, hDirOk, hSymmOk⟩
  have hSizes : ∀ u < nG, ProdRowSizeOK nL nR sizesL sizesR sizesG rowsPacked u :=
    fun u hu => checkProductSizesRange_sound hSzOk u (Nat.zero_le u) (by simpa using hu)
  have hDir : ∀ u < nG, DirectProdRowOK nG sepLByA sepRByA rowsPacked sepUpperPacked u :=
    fun u hu => checkDirectProductRange_sound hDirOk u (Nat.zero_le u) (by simpa using hu)
  have hSymm : ∀ u < nG, SymmRowOK nG sepUpperPacked sepGByA u :=
    fun u hu => checkBandsMatchUpperRange_sound hSymmOk u (Nat.zero_le u) (by simpa using hu)
  exact validShape_of_product_core hd hL hR hSizes hSymm
    (fun u hu => (hDir u hu).1)
    (fun u hu v hv => ((hDir u hu).2 v hv).2)

/-! ### 5b. Hinted `2D` Tiled Product Soundness (Single-Batch and Multi-Shard) -/

/-- Semantic validity of one tile rectangle `(uLo, uCnt, vLo, V)` directly against `sepGByA`. -/
def TileRectOK (sepLByA sepRByA : BST (BST ℕ)) (rowsPacked : BST ℕ)
    (sepGByA : BST (BST ℕ)) (nG : ℕ) (rect : ℕ × ℕ × ℕ × ℕ) : Prop :=
  TilePairChecks sepLByA sepRByA rowsPacked sepGByA
    rect.1 (min (min nG (rect.2.2.1 + rect.2.2.2)) (rect.1 + rect.2.1))
    rect.2.2.1 (min nG (rect.2.2.1 + rect.2.2.2))

theorem checkProductTileBatch_sound
    {sepLByA sepRByA sepGByA : BST (BST ℕ)} {sepRPacked rowsPacked : BST ℕ}
    {nL nR nG : ℕ}
    (hSepR : RPackedSoundProp nR sepRPacked sepRByA)
    (hRowsBound : ∀ u < nG, ∀ p ∈ unpackPairsFO (rowsPacked.getD 0 u), p.1 < nL ∧ p.2 < nR) :
    ∀ {specs : List TileSpec},
      checkProductTileBatch sepLByA sepRPacked rowsPacked sepGByA nG specs = true →
      ∀ rect ∈ tileSpecRects specs, TileRectOK sepLByA sepRByA rowsPacked sepGByA nG rect
  | [], _, _, h => by rw [tileSpecRects_nil] at h; nomatch h
  | t :: rest, hOk, rect, hMem => by
      rw [checkProductTileBatch_cons] at hOk
      rw [tileSpecRects_cons] at hMem
      cases h1 : checkProductTile sepLByA sepRPacked rowsPacked sepGByA nG
          t.uLo t.uCnt t.vLo t.V t.wBits t.actAvPacked t.bvGroups t.auHints t.buGroups
      · rw [h1] at hOk; simp at hOk
      · rw [h1] at hOk
        simp only [bcond_eq_ite, ↓reduceIte] at hOk
        rcases List.mem_cons.mp hMem with rfl | htl
        · exact checkProductTile_sound hSepR hRowsBound h1
        · exact checkProductTileBatch_sound hSepR hRowsBound hOk rect htl

theorem tileRectOK_append {sepLByA sepRByA sepGByA : BST (BST ℕ)} {rowsPacked : BST ℕ}
    {nG : ℕ} {rs₁ rs₂ : List (ℕ × ℕ × ℕ × ℕ)}
    (h₁ : ∀ r ∈ rs₁, TileRectOK sepLByA sepRByA rowsPacked sepGByA nG r)
    (h₂ : ∀ r ∈ rs₂, TileRectOK sepLByA sepRByA rowsPacked sepGByA nG r) :
    ∀ r ∈ rs₁ ++ rs₂, TileRectOK sepLByA sepRByA rowsPacked sepGByA nG r := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact h₁ r h
  · exact h₂ r h

theorem checkTiledProductMeta_sound {nL nR nG : ℕ} {sizesL sizesR sizesG : BST ℕ}
    {sepRPacked : BST ℕ} {sepRByA : BST (BST ℕ)}
    {rowsPacked : BST ℕ} {sepGByA : BST (BST ℕ)}
    {sizeChunks symmChunks : List (ℕ × ℕ)}
    (hMeta : checkTiledProductMeta nL nR nG sizesL sizesR sizesG sepRPacked sepRByA
      rowsPacked sepGByA sizeChunks symmChunks = true) :
    (∀ u < nG, ProdRowSizeOK nL nR sizesL sizesR sizesG rowsPacked u) ∧
    (∀ u < nG, LowerSymmRowOK sepGByA u) ∧
    RPackedSoundProp nR sepRPacked sepRByA ∧
    (∀ u < nG, ∀ p ∈ unpackPairsFO (rowsPacked.getD 0 u), p.1 < nL ∧ p.2 < nR) := by
  unfold checkTiledProductMeta at hMeta
  simp only [Bool.and_eq_true] at hMeta
  rcases hMeta with ⟨hSzCov, hSzBatch, hSymmCov, hSymmBatch, hROk⟩
  have hSizes : ∀ u < nG, ProdRowSizeOK nL nR sizesL sizesR sizesG rowsPacked u :=
    checkRangeCovers_sound 0 sizeChunks hSzCov (fun _ h => by simp at h)
      (checkProductSizesBatch_sound hSzBatch)
  have hLowerSymm : ∀ u < nG, LowerSymmRowOK sepGByA u :=
    checkRangeCovers_sound 0 symmChunks hSymmCov (fun _ h => by simp at h)
      (checkLowerSymmBatch_sound hSymmBatch)
  exact ⟨hSizes, hLowerSymm, checkRPackedSound_sound hROk, fun u hu => (hSizes u hu).2.1⟩

/-- Multi-shard tiled `product` soundness theorem: combines `checkTiledProductMeta`,
`checkTileListCovers`, and arbitrarily many `TileRectOK` shard batches into `ValidShape`. -/
theorem validShape_of_tiledProduct {dL dR d nL nR nG : ℕ}
    {sizesL sizesR sizesG sepRPacked rowsPacked : BST ℕ}
    {sepLByA sepRByA sepGByA : BST (BST ℕ)}
    {sizeChunks symmChunks : List (ℕ × ℕ)}
    {tileRects : List (ℕ × ℕ × ℕ × ℕ)}
    (hd : dL + dR = d)
    (hL : ValidShape dL nL sizesL sepLByA)
    (hR : ValidShape dR nR sizesR sepRByA)
    (hMeta : checkTiledProductMeta nL nR nG sizesL sizesR sizesG sepRPacked sepRByA
      rowsPacked sepGByA sizeChunks symmChunks = true)
    (hCov : checkTileListCovers nG tileRects = true)
    (hTiles : ∀ rect ∈ tileRects, TileRectOK sepLByA sepRByA rowsPacked sepGByA nG rect) :
    ValidShape d nG sizesG sepGByA := by
  rcases checkTiledProductMeta_sound hMeta with ⟨hSizes, hLowerSymm, _, _⟩
  let PairOK (u v : ℕ) : Prop :=
    (u < v → sepBit sepGByA u v = true →
      ∀ p ∈ unpackPairsFO (rowsPacked.getD 0 u),
      ∀ q ∈ unpackPairsFO (rowsPacked.getD 0 v),
        sepBit sepLByA p.1 q.1 = true ∨ sepBit sepRByA p.2 q.2 = true) ∧
    (u = v →
      ∀ p ∈ unpackPairsFO (rowsPacked.getD 0 u),
      ∀ q ∈ unpackPairsFO (rowsPacked.getD 0 u),
        p ≠ q → sepBit sepLByA p.1 q.1 = true ∨ sepBit sepRByA p.2 q.2 = true)
  have hAllUV : ∀ u v, u ≤ v → v < nG → PairOK u v := by
    refine checkTileListCovers_sound hCov (fun rect hMem u v _ hIn => ?_)
    rcases rect with ⟨uLo, uCnt, vLo, V⟩
    dsimp only [InTileRect] at hIn
    rcases hIn with ⟨hu1, hu2, hv1, hv2⟩
    have hT := hTiles (uLo, uCnt, vLo, V) hMem u hu1 hu2
    refine ⟨fun huv hSep => hT.1 v hv1 hv2 huv hSep, fun huvEq => ?_⟩
    subst huvEq
    exact hT.2 hv1 hv2
  rcases hL with ⟨wordsL, hIntraL, hCardL, hSepL⟩
  rcases hR with ⟨wordsR, hIntraR, hCardR, hSepR⟩
  let F := prodPairWords hd wordsL wordsR
  let words (u : ℕ) : Finset (Fin d → Fin 7) :=
    unionTerms F (unpackPairsFO (rowsPacked.getD 0 u))
  have hPairToWordSep : ∀ {p q : ℕ × ℕ},
      p.1 < nL ∧ p.2 < nR → q.1 < nL ∧ q.2 < nR →
      (sepBit sepLByA p.1 q.1 = true ∨ sepBit sepRByA p.2 q.2 = true) →
      ∀ f ∈ F p, ∀ g ∈ F q, WordSeparated (SimpleGraph.cycleGraph 7) f g := by
    intro p q hpB hqB hOr
    apply prodPairWords_cross_sep hd
    rcases hOr with hSL | hSR
    · exact Or.inl (hSepL p.1 hpB.1 q.1 hqB.1 hSL)
    · exact Or.inr (hSepR p.2 hpB.2 q.2 hqB.2 hSR)
  have hIntraPair : ∀ u < nG,
      (unpackPairsFO (rowsPacked.getD 0 u)).Pairwise
        (fun p q => sepBit sepLByA p.1 q.1 = true ∨ sepBit sepRByA p.2 q.2 = true) := by
    intro u hu
    have hNodup : (unpackPairsFO (rowsPacked.getD 0 u)).Nodup := (hSizes u hu).1
    have hNePair : (unpackPairsFO (rowsPacked.getD 0 u)).Pairwise (· ≠ ·) :=
      List.nodup_iff_pairwise_ne.mp hNodup
    have hDiag := (hAllUV u u (le_refl u) hu).2 rfl
    exact List.Pairwise.imp_of_mem (fun {p q} hp hq hne => hDiag p hp q hq hne) hNePair
  refine ⟨words, ?_, ?_, ?_⟩
  · intro u hu
    rcases hSizes u hu with ⟨_, hBnd, _⟩
    refine unionTerms_intra_sep ?_ ?_
    · intro p hp
      rcases hBnd p hp with ⟨ha, hb⟩
      exact prodPairWords_intra_sep hd (hIntraL p.1 ha) (hIntraR p.2 hb)
    · exact List.Pairwise.imp_of_mem
        (fun {p q} hp hq hpq => hPairToWordSep (hBnd p hp) (hBnd q hq) hpq)
        (hIntraPair u hu)
  · intro u hu
    rcases hSizes u hu with ⟨_, hBnd, hSzEq⟩
    have hPairSep := List.Pairwise.imp_of_mem
      (fun {p q} hp hq hpq => hPairToWordSep (hBnd p hp) (hBnd q hq) hpq)
      (hIntraPair u hu)
    dsimp only [words]
    rw [unionTerms_card (G := SimpleGraph.cycleGraph 7) hPairSep, hSzEq]
    congr 1
    apply List.map_congr_left
    intro p hp
    rcases hBnd p hp with ⟨ha, hb⟩
    dsimp only [F]
    rw [prodPairWords_card, hCardL p.1 ha, hCardR p.2 hb]
  · intro u hu v hv hSep
    rcases lt_trichotomy u v with huv | rfl | hvu
    · have hBndU := (hSizes u hu).2.1
      have hBndV := (hSizes v hv).2.1
      have hUP := (hAllUV u v (Nat.le_of_lt huv) hv).1 huv hSep
      exact unionTerms_cross_sep (fun p hp q hq =>
        hPairToWordSep (hBndU p hp) (hBndV q hq) (hUP p hp q hq))
    · unfold sepBit at hSep; simp at hSep
    · have hRev : sepBit sepGByA v u = true := hLowerSymm u hu v hvu hSep
      have hBndU := (hSizes u hu).2.1
      have hBndV := (hSizes v hv).2.1
      have hUP := (hAllUV v u (Nat.le_of_lt hvu) hu).1 hvu hRev
      intro f hf g hg
      exact (unionTerms_cross_sep
        (fun p hp q hq => hPairToWordSep (hBndV p hp) (hBndU q hq) (hUP p hp q hq))
        g hg f hf).symm

/-- Single-batch convenience wrapper when all `TileSpec`s of a tiled `product` shape live in one
module. -/
theorem validShape_of_singleBatchProduct {dL dR d nL nR nG : ℕ}
    {sizesL sizesR sizesG sepRPacked rowsPacked : BST ℕ}
    {sepLByA sepRByA sepGByA : BST (BST ℕ)}
    {sizeChunks symmChunks : List (ℕ × ℕ)}
    {specs : List TileSpec}
    (hd : dL + dR = d)
    (hL : ValidShape dL nL sizesL sepLByA)
    (hR : ValidShape dR nR sizesR sepRByA)
    (hMeta : checkTiledProductMeta nL nR nG sizesL sizesR sizesG sepRPacked sepRByA
      rowsPacked sepGByA sizeChunks symmChunks = true)
    (hCov : checkTileListCovers nG (tileSpecRects specs) = true)
    (hBatch : checkProductTileBatch sepLByA sepRPacked rowsPacked sepGByA nG specs = true) :
    ValidShape d nG sizesG sepGByA := by
  rcases checkTiledProductMeta_sound hMeta with ⟨_, _, hSepR, hRowsBnd⟩
  exact validShape_of_tiledProduct hd hL hR hMeta hCov
    (checkProductTileBatch_sound hSepR hRowsBnd hBatch)

end

end TruthMines.ShannonCapacitySevenCycle
