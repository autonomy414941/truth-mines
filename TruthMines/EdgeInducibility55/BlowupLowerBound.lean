module

public import TruthMines.EdgeInducibility55.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic.Ring

/-!
# Blow-Up Lower Bound `λ_{5, 5} ≥ 45 / 128`

Constructs the uniform blow-up `blowupGraph n` on `Fin n` of the self-complementary 4-part
looped-path pattern `P = (4, {00, 01, 12, 23, 33})` of Bodnár and Pikhurko (*Electron. J. Combin.*
**33**(2), #P2.39, 2026, Section 6 & Table 4), and proves the explicit finite-`n` lower bound

`360 * Nat.choose (n / 4) 5 ≤ edgeInducibilityCount 5 5 (blowupGraph n)`

for all `n : ℕ`, yielding `(45 : ℝ) / 128 - 45 / (n : ℝ) ≤ edgeInducibilityDensity 5 5 (blowupGraph n)`
for all `n ≥ 20`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.EdgeInducibility55

/-- Adjacency matrix of the 4-part looped-path pattern `P = (4, {00, 01, 12, 23, 33})`
on `Fin 4`: loops at parts `0` and `3` (cliques) and edges `0-1`, `1-2`, `2-3` (independent
sets at `1` and `2`). -/
def patternAdj (a b : Fin 4) : Bool :=
  (a.val == 0 && b.val == 0) ||
  (a.val == 0 && b.val == 1) || (a.val == 1 && b.val == 0) ||
  (a.val == 1 && b.val == 2) || (a.val == 2 && b.val == 1) ||
  (a.val == 2 && b.val == 3) || (a.val == 3 && b.val == 2) ||
  (a.val == 3 && b.val == 3)

theorem patternAdj_symm : ∀ a b : Fin 4, patternAdj a b = patternAdj b a := by
  decide

/-- Part assignment `v ↦ v mod 4` on `Fin n`. -/
def partOf {n : ℕ} (v : Fin n) : Fin 4 :=
  ⟨v.val % 4, Nat.mod_lt _ (by decide)⟩

/-- Boolean adjacency of the balanced 4-part blow-up graph on `Fin n`. -/
def blowupAdj {n : ℕ} (u v : Fin n) : Bool :=
  !(u == v) && patternAdj (partOf u) (partOf v)

theorem blowupAdj_symm {n : ℕ} (u v : Fin n) : blowupAdj u v = blowupAdj v u := by
  unfold blowupAdj
  rw [patternAdj_symm (partOf u) (partOf v)]
  by_cases h : u = v
  · subst h; rfl
  · have huv : (u == v) = false := beq_false_of_ne h
    have hvu : (v == u) = false := beq_false_of_ne (Ne.symm h)
    rw [huv, hvu]

theorem blowupAdj_irrefl {n : ℕ} (u : Fin n) : blowupAdj u u = false := by
  unfold blowupAdj
  have hu : (u == u) = true := beq_self_eq_true u
  rw [hu]
  rfl

/-- Explicit `n`-vertex blow-up of the 4-part looped-path pattern `P`. -/
def blowupGraph (n : ℕ) : SimpleGraph (Fin n) :=
  mkBoolGraph blowupAdj blowupAdj_symm blowupAdj_irrefl

theorem blowupGraph_adj {n : ℕ} (u v : Fin n) :
    (blowupGraph n).Adj u v ↔ u ≠ v ∧ patternAdj (partOf u) (partOf v) = true := by
  change blowupAdj u v = true ↔ _
  unfold blowupAdj
  simp [Bool.and_eq_true]

/-- Base-4 decoding of `m ∈ Fin 1024` into a 5-tuple of parts `Fin 5 → Fin 4`. -/
def decodeColoring (m : Fin 1024) (k : Fin 5) : Fin 4 :=
  ⟨(m.val / 4 ^ k.val) % 4, Nat.mod_lt _ (by decide)⟩

theorem decodeColoring_injective : Function.Injective decodeColoring := by
  intro m1 m2 heq
  have h0 : (decodeColoring m1 ⟨0, by decide⟩).val = (decodeColoring m2 ⟨0, by decide⟩).val :=
    congrArg Fin.val (congrFun heq ⟨0, by decide⟩)
  have h1 : (decodeColoring m1 ⟨1, by decide⟩).val = (decodeColoring m2 ⟨1, by decide⟩).val :=
    congrArg Fin.val (congrFun heq ⟨1, by decide⟩)
  have h2 : (decodeColoring m1 ⟨2, by decide⟩).val = (decodeColoring m2 ⟨2, by decide⟩).val :=
    congrArg Fin.val (congrFun heq ⟨2, by decide⟩)
  have h3 : (decodeColoring m1 ⟨3, by decide⟩).val = (decodeColoring m2 ⟨3, by decide⟩).val :=
    congrArg Fin.val (congrFun heq ⟨3, by decide⟩)
  have h4 : (decodeColoring m1 ⟨4, by decide⟩).val = (decodeColoring m2 ⟨4, by decide⟩).val :=
    congrArg Fin.val (congrFun heq ⟨4, by decide⟩)
  dsimp [decodeColoring] at h0 h1 h2 h3 h4
  have hm1 : m1.val < 1024 := m1.isLt
  have hm2 : m2.val < 1024 := m2.isLt
  ext
  omega

/-- Computable edge count induced by a coded 5-tuple `m : Fin 1024`. -/
def codeEdgeCount (m : Fin 1024) : ℕ :=
  ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
    (fun p => decide (p.1 < p.2) &&
      patternAdj (decodeColoring m p.1) (decodeColoring m p.2))).card

/-- The `360` out of `4^5 = 1024` part codes `m : Fin 1024` inducing `5` edges. -/
def goodCodes : Finset (Fin 1024) :=
  (Finset.univ : Finset (Fin 1024)).filter (fun m => codeEdgeCount m == 5)

theorem card_goodCodes : goodCodes.card = 360 := by
  decide +kernel

/-- Strictly increasing 5-vertex embedding into `Fin n` associated to a code `m : Fin 1024`
and a 5-element block-index subset `J ⊆ Finset.range (n / 4)`. -/
def blowupTuple {n : ℕ} (m : Fin 1024) (J : Finset ℕ)
    (hJ_sub : J ⊆ Finset.range (n / 4)) (hJ_card : J.card = 5) (k : Fin 5) : Fin n :=
  ⟨4 * (J.orderEmbOfFin hJ_card k) + (decodeColoring m k).val, by
    have hmem : J.orderEmbOfFin hJ_card k ∈ J := Finset.orderEmbOfFin_mem J hJ_card k
    have hlt : J.orderEmbOfFin hJ_card k < n / 4 := Finset.mem_range.mp (hJ_sub hmem)
    have hck : (decodeColoring m k).val < 4 := (decodeColoring m k).isLt
    have hdiv : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
    omega⟩

theorem blowupTuple_div {n : ℕ} (m : Fin 1024) (J : Finset ℕ)
    (hJ_sub : J ⊆ Finset.range (n / 4)) (hJ_card : J.card = 5) (k : Fin 5) :
    (blowupTuple m J hJ_sub hJ_card k).val / 4 = J.orderEmbOfFin hJ_card k := by
  dsimp [blowupTuple]
  have hck : (decodeColoring m k).val < 4 := (decodeColoring m k).isLt
  omega

theorem blowupTuple_partOf {n : ℕ} (m : Fin 1024) (J : Finset ℕ)
    (hJ_sub : J ⊆ Finset.range (n / 4)) (hJ_card : J.card = 5) (k : Fin 5) :
    partOf (blowupTuple m J hJ_sub hJ_card k) = decodeColoring m k := by
  ext
  dsimp [partOf, blowupTuple]
  have hck : (decodeColoring m k).val < 4 := (decodeColoring m k).isLt
  omega

theorem blowupTuple_injective {n : ℕ} (m : Fin 1024) (J : Finset ℕ)
    (hJ_sub : J ⊆ Finset.range (n / 4)) (hJ_card : J.card = 5) :
    Function.Injective (blowupTuple m J hJ_sub hJ_card) := by
  intro a b hab
  have hdiv : (blowupTuple m J hJ_sub hJ_card a).val / 4 =
      (blowupTuple m J hJ_sub hJ_card b).val / 4 := by rw [hab]
  rw [blowupTuple_div, blowupTuple_div] at hdiv
  exact (J.orderEmbOfFin hJ_card).injective hdiv

/-- The 5-element vertex subset of `Fin n` constructed from `(m, J)`. -/
def blowupSubset {n : ℕ} (m : Fin 1024) (J : Finset ℕ)
    (hJ_sub : J ⊆ Finset.range (n / 4)) (hJ_card : J.card = 5) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin 5)).image (blowupTuple m J hJ_sub hJ_card)

theorem card_blowupSubset {n : ℕ} (m : Fin 1024) (J : Finset ℕ)
    (hJ_sub : J ⊆ Finset.range (n / 4)) (hJ_card : J.card = 5) :
    (blowupSubset m J hJ_sub hJ_card).card = 5 := by
  unfold blowupSubset
  rw [Finset.card_image_of_injective _ (blowupTuple_injective m J hJ_sub hJ_card)]
  simp

theorem blowupSubset_image_div {n : ℕ} (m : Fin 1024) (J : Finset ℕ)
    (hJ_sub : J ⊆ Finset.range (n / 4)) (hJ_card : J.card = 5) :
    (blowupSubset m J hJ_sub hJ_card).image (fun v : Fin n => v.val / 4) = J := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    unfold blowupSubset at hx
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
    rw [blowupTuple_div]
    exact Finset.orderEmbOfFin_mem J hJ_card k
  · unfold blowupSubset
    rw [Finset.image_image]
    have hinj : Function.Injective ((fun v : Fin n => v.val / 4) ∘ blowupTuple m J hJ_sub hJ_card) := by
      intro a b hab
      dsimp [Function.comp] at hab
      rw [blowupTuple_div, blowupTuple_div] at hab
      exact (J.orderEmbOfFin hJ_card).injective hab
    rw [Finset.card_image_of_injective _ hinj, hJ_card]
    simp

/-- Induced edge count of `blowupSubset m J` in `blowupGraph n` equals `codeEdgeCount m`. -/
theorem induced_edgeCard_blowupSubset {n : ℕ} (m : Fin 1024) (J : Finset ℕ)
    (hJ_sub : J ⊆ Finset.range (n / 4)) (hJ_card : J.card = 5) :
    open Classical in
    ((blowupGraph n).induce (blowupSubset m J hJ_sub hJ_card : Set (Fin n))).edgeFinset.card =
      codeEdgeCount m := by
  classical
  set S := blowupSubset m J hJ_sub hJ_card
  set f := blowupTuple m J hJ_sub hJ_card
  have hf_inj : Function.Injective f := blowupTuple_injective m J hJ_sub hJ_card
  have hf_mem : ∀ k : Fin 5, f k ∈ S := fun k => Finset.mem_image_of_mem f (Finset.mem_univ k)
  let mkVertS (k : Fin 5) : {x : Fin n // x ∈ S} := ⟨f k, hf_mem k⟩
  unfold codeEdgeCount
  symm
  refine Finset.card_bij
    (fun (p : Fin 5 × Fin 5) _ => s(mkVertS p.1, mkVertS p.2))
    ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      decide_eq_true_eq] at hp
    rw [SimpleGraph.mem_edgeFinset]
    change (blowupGraph n).Adj (f p.1) (f p.2)
    rw [blowupGraph_adj]
    refine ⟨fun h => (ne_of_lt hp.1) (hf_inj h), ?_⟩
    dsimp [f]
    rw [blowupTuple_partOf, blowupTuple_partOf]
    exact hp.2
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      decide_eq_true_eq] at hp1 hp2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha : p1.1 = p2.1 := hf_inj (Subtype.ext_iff.mp h1)
      have hb : p1.2 = p2.2 := hf_inj (Subtype.ext_iff.mp h2)
      exact Prod.ext ha hb
    · have ha : p1.1 = p2.2 := hf_inj (Subtype.ext_iff.mp h1)
      have hb : p1.2 = p2.1 := hf_inj (Subtype.ext_iff.mp h2)
      omega
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : (blowupGraph n).Adj u.1 v.1 := he
      rw [blowupGraph_adj] at huv
      rcases huv with ⟨huv_ne, huv_pat⟩
      rcases Finset.mem_image.mp u.2 with ⟨a, _, ha⟩
      rcases Finset.mem_image.mp v.2 with ⟨b, _, hb⟩
      have hab_ne : a ≠ b := by
        intro h; subst h; exact huv_ne (ha.symm.trans hb)
      have hpat : patternAdj (decodeColoring m a) (decodeColoring m b) = true := by
        have h1 : partOf u.1 = decodeColoring m a := by
          rw [← ha]; exact blowupTuple_partOf m J hJ_sub hJ_card a
        have h2 : partOf v.1 = decodeColoring m b := by
          rw [← hb]; exact blowupTuple_partOf m J hJ_sub hJ_card b
        rw [h1, h2] at huv_pat
        exact huv_pat
      have hu_eq : mkVertS a = u := Subtype.ext ha
      have hv_eq : mkVertS b = v := Subtype.ext hb
      rcases lt_or_gt_of_ne hab_ne with hlt | hgt
      · refine ⟨(a, b), ?_, ?_⟩
        · simp [hlt, hpat]
        · dsimp; rw [hu_eq, hv_eq]
      · refine ⟨(b, a), ?_, ?_⟩
        · rw [patternAdj_symm] at hpat
          simp [hgt, hpat]
        · dsimp; rw [hu_eq, hv_eq, Sym2.eq_swap]

private lemma blowupGraph_count_ge_of_codes (n : ℕ) (C : Finset (Fin 1024))
    (hC : ∀ m ∈ C, codeEdgeCount m = 5) :
    C.card * Nat.choose (n / 4) 5 ≤ edgeInducibilityCount 5 5 (blowupGraph n) := by
  classical
  unfold edgeInducibilityCount
  let B := Finset.powersetCard 5 (Finset.range (n / 4))
  have hP_card : (C ×ˢ B).card = C.card * Nat.choose (n / 4) 5 := by
    rw [Finset.card_product]
    simp [B, Finset.card_powersetCard]
  rw [← hP_card]
  refine Finset.card_le_card_of_injOn
    (fun (x : Fin 1024 × Finset ℕ) =>
      if hx : x.2 ⊆ Finset.range (n / 4) ∧ x.2.card = 5 then
        blowupSubset x.1 x.2 hx.1 hx.2
      else ∅)
    ?_ ?_
  · intro x hx
    rcases Finset.mem_product.mp hx with ⟨hc, hJ⟩
    have hJ' : x.2 ⊆ Finset.range (n / 4) ∧ x.2.card = 5 := Finset.mem_powersetCard.mp hJ
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hJ'), Finset.mem_coe, Finset.mem_filter,
      Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, card_blowupSubset x.1 x.2 hJ'.1 hJ'.2⟩, ?_⟩
    rw [induced_edgeCard_blowupSubset]
    exact hC x.1 hc
  · intro x1 hx1 x2 hx2 heq
    rcases Finset.mem_product.mp hx1 with ⟨_, hJ1⟩
    rcases Finset.mem_product.mp hx2 with ⟨_, hJ2⟩
    have h1 : x1.2 ⊆ Finset.range (n / 4) ∧ x1.2.card = 5 := Finset.mem_powersetCard.mp hJ1
    have h2 : x2.2 ⊆ Finset.range (n / 4) ∧ x2.2.card = 5 := Finset.mem_powersetCard.mp hJ2
    dsimp only at heq
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at heq
    have hJ_eq : x1.2 = x2.2 := by
      have himg := congrArg (fun S : Finset (Fin n) => S.image (fun v => v.val / 4)) heq
      rwa [blowupSubset_image_div, blowupSubset_image_div] at himg
    rcases x1 with ⟨m1, J1⟩
    rcases x2 with ⟨m2, J2⟩
    dsimp at hJ_eq h1 h2 heq
    subst hJ_eq
    have hc_eq : decodeColoring m1 = decodeColoring m2 := by
      funext k
      have hmem : blowupTuple m1 J1 h1.1 h1.2 k ∈ blowupSubset m2 J1 h2.1 h2.2 := by
        rw [← heq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
      rcases Finset.mem_image.mp hmem with ⟨k', _, hk'⟩
      have hdiv : (blowupTuple m2 J1 h2.1 h2.2 k').val / 4 =
          (blowupTuple m1 J1 h1.1 h1.2 k).val / 4 := by rw [hk']
      rw [blowupTuple_div, blowupTuple_div] at hdiv
      have hk_eq : k' = k := (J1.orderEmbOfFin h1.2).injective hdiv
      rw [hk_eq] at hk'
      have hpart : partOf (blowupTuple m2 J1 h2.1 h2.2 k) =
          partOf (blowupTuple m1 J1 h1.1 h1.2 k) := by rw [hk']
      rw [blowupTuple_partOf, blowupTuple_partOf] at hpart
      exact hpart.symm
    exact Prod.ext (decodeColoring_injective hc_eq) rfl

/-- Exact finite-`n` combinatorial lower bound: `blowupGraph n` contains at least
`360 * C(⌊n / 4⌋, 5)` five-vertex subsets inducing `5` edges. -/
theorem blowupGraph_count_ge (n : ℕ) :
    360 * Nat.choose (n / 4) 5 ≤ edgeInducibilityCount 5 5 (blowupGraph n) := by
  rw [← card_goodCodes]
  apply blowupGraph_count_ge_of_codes
  intro m hm
  simp only [goodCodes, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hm
  exact hm

private lemma choose5_mul_120 (m : ℕ) :
    120 * Nat.choose m 5 = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) := by
  have hdesc : Nat.descFactorial m 5 = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) := by
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
    ring
  have hfact : Nat.factorial 5 = 120 := by decide
  rw [← hfact, ← Nat.descFactorial_eq_factorial_mul_choose, hdesc]

/-- Explicit `O(1 / n)` lower bound on `edgeInducibilityDensity 5 5 (blowupGraph n)` for all
`n ≥ 20`: `45 / 128 - 45 / n ≤ edgeInducibilityDensity 5 5 (blowupGraph n)`. -/
theorem blowupGraph_density_ge {n : ℕ} (hn : 20 ≤ n) :
    (45 : ℝ) / 128 - 45 / (n : ℝ) ≤ edgeInducibilityDensity 5 5 (blowupGraph n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hchoose_pos_nat : 0 < Nat.choose n 5 := Nat.choose_pos (by omega)
  have hchoose_pos : (0 : ℝ) < (Nat.choose n 5 : ℝ) := by exact_mod_cast hchoose_pos_nat
  unfold edgeInducibilityDensity
  have hcnt : (360 * Nat.choose (n / 4) 5 : ℝ) ≤
      (edgeInducibilityCount 5 5 (blowupGraph n) : ℝ) := by
    exact_mod_cast blowupGraph_count_ge n
  refine le_trans ?_ (div_le_div_of_nonneg_right hcnt hchoose_pos.le)
  rw [le_div_iff₀ hchoose_pos]
  set q := n / 4
  have hq4 : 4 ≤ q := by omega
  have hq_real : ((n : ℝ) - 19) / 4 ≤ (q : ℝ) - 4 := by
    have h1 : n ≤ 4 * q + 3 := by omega
    have hcast : (n : ℝ) ≤ 4 * (q : ℝ) + 3 := by exact_mod_cast h1
    linarith
  have hn19_nn : 0 ≤ ((n : ℝ) - 19) / 4 := by
    have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow5 : (((n : ℝ) - 19) / 4) ^ 5 ≤ ((q : ℝ) - 4) ^ 5 :=
    pow_le_pow_left₀ hn19_nn hq_real 5
  have hq_choose : ((q : ℝ) - 4) ^ 5 ≤ 120 * (Nat.choose q 5 : ℝ) := by
    have hid_nat := choose5_mul_120 q
    have hsub1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      have : 1 ≤ q := by omega
      exact_mod_cast Nat.cast_sub (R := ℝ) this
    have hsub2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
      have : 2 ≤ q := by omega
      exact_mod_cast Nat.cast_sub (R := ℝ) this
    have hsub3 : ((q - 3 : ℕ) : ℝ) = (q : ℝ) - 3 := by
      have : 3 ≤ q := by omega
      exact_mod_cast Nat.cast_sub (R := ℝ) this
    have hsub4 : ((q - 4 : ℕ) : ℝ) = (q : ℝ) - 4 := by
      have : 4 ≤ q := by omega
      exact_mod_cast Nat.cast_sub (R := ℝ) this
    have hid : 120 * (Nat.choose q 5 : ℝ) =
        (q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) * ((q : ℝ) - 3) * ((q : ℝ) - 4) := by
      have hcast : ((120 * Nat.choose q 5 : ℕ) : ℝ) =
          ((q * (q - 1) * (q - 2) * (q - 3) * (q - 4) : ℕ) : ℝ) := by rw [hid_nat]
      push_cast at hcast
      rw [hsub1, hsub2, hsub3, hsub4] at hcast
      exact hcast
    rw [hid]
    have hqm4 : 0 ≤ (q : ℝ) - 4 := le_trans hn19_nn hq_real
    have hp2 : ((q : ℝ) - 4) ^ 2 ≤ (q : ℝ) * ((q : ℝ) - 1) := by nlinarith
    have hp3 : ((q : ℝ) - 4) ^ 3 ≤ ((q : ℝ) - 4) ^ 2 * ((q : ℝ) - 2) := by
      nlinarith [sq_nonneg ((q : ℝ) - 4)]
    have hp3' : ((q : ℝ) - 4) ^ 2 * ((q : ℝ) - 2) ≤
        (q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) :=
      mul_le_mul_of_nonneg_right hp2 (by linarith)
    have hp4 : ((q : ℝ) - 4) ^ 4 ≤ ((q : ℝ) - 4) ^ 3 * ((q : ℝ) - 3) := by
      have : 0 ≤ ((q : ℝ) - 4) ^ 3 := pow_nonneg hqm4 3
      nlinarith
    have hp4' : ((q : ℝ) - 4) ^ 3 * ((q : ℝ) - 3) ≤
        (q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) * ((q : ℝ) - 3) :=
      mul_le_mul_of_nonneg_right (hp3.trans hp3') (by linarith)
    calc ((q : ℝ) - 4) ^ 5
        = ((q : ℝ) - 4) ^ 4 * ((q : ℝ) - 4) := by ring
      _ ≤ (q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) * ((q : ℝ) - 3) * ((q : ℝ) - 4) :=
          mul_le_mul_of_nonneg_right (hp4.trans hp4') hqm4
  have hn_choose : 120 * (Nat.choose n 5 : ℝ) ≤ (n : ℝ) ^ 5 := by
    have hid_nat := choose5_mul_120 n
    have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : 1 ≤ n := by omega
      exact_mod_cast Nat.cast_sub (R := ℝ) this
    have hsub2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      have : 2 ≤ n := by omega
      exact_mod_cast Nat.cast_sub (R := ℝ) this
    have hsub3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
      have : 3 ≤ n := by omega
      exact_mod_cast Nat.cast_sub (R := ℝ) this
    have hsub4 : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by
      have : 4 ≤ n := by omega
      exact_mod_cast Nat.cast_sub (R := ℝ) this
    have hid : 120 * (Nat.choose n 5 : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) := by
      have hcast : ((120 * Nat.choose n 5 : ℕ) : ℝ) =
          ((n * (n - 1) * (n - 2) * (n - 3) * (n - 4) : ℕ) : ℝ) := by rw [hid_nat]
      push_cast at hcast
      rw [hsub1, hsub2, hsub3, hsub4] at hcast
      exact hcast
    rw [hid]
    have hn20 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h2 : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤ (n : ℝ) ^ 3 := by
      calc (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)
          ≤ (n : ℝ) ^ 2 * (n : ℝ) := mul_le_mul h1 (by linarith) (by linarith) (by positivity)
        _ = (n : ℝ) ^ 3 := by ring
    have h3 : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) ≤ (n : ℝ) ^ 4 := by
      calc (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)
          ≤ (n : ℝ) ^ 3 * (n : ℝ) := mul_le_mul h2 (by linarith) (by linarith) (by positivity)
        _ = (n : ℝ) ^ 4 := by ring
    calc (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4)
        ≤ (n : ℝ) ^ 4 * (n : ℝ) := mul_le_mul h3 (by linarith) (by linarith) (by positivity)
      _ = (n : ℝ) ^ 5 := by ring
  have hbern_exact : (n : ℝ) ^ 5 - 95 * (n : ℝ) ^ 4 ≤ ((n : ℝ) - 19) ^ 5 := by
    have hn20 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    set u := (n : ℝ) - 19
    have hu : 1 ≤ u := by dsimp [u]; linarith
    have hnu : (n : ℝ) = u + 19 := by dsimp [u]; ring
    rw [hnu]
    have hpoly : u ^ 5 - ((u + 19) ^ 5 - 95 * (u + 19) ^ 4) =
        3610 * u ^ 3 + 137180 * u ^ 2 + 1954815 * u + 9904396 := by ring
    have hpos_poly : 0 ≤ 3610 * u ^ 3 + 137180 * u ^ 2 + 1954815 * u + 9904396 := by positivity
    linarith
  have h128 : (n : ℝ) ^ 5 - 128 * (n : ℝ) ^ 4 ≤ ((n : ℝ) - 19) ^ 5 := by
    have : 0 ≤ (n : ℝ) ^ 4 := by positivity
    linarith
  rcases le_or_gt n 128 with hle128 | hgt128
  · have hcast128 : (n : ℝ) ≤ 128 := by exact_mod_cast hle128
    have hneg : (45 : ℝ) / 128 - 45 / (n : ℝ) ≤ 0 := by
      rw [sub_nonpos, div_le_div_iff₀ (by norm_num) hn_pos]
      linarith
    have hprod_le : ((45 : ℝ) / 128 - 45 / (n : ℝ)) * (Nat.choose n 5 : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg hchoose_pos.le
    exact hprod_le.trans (by positivity)
  · have hcast128 : (128 : ℝ) < (n : ℝ) := by exact_mod_cast hgt128
    have hpos_coeff : 0 < (45 : ℝ) / 128 - 45 / (n : ℝ) := by
      rw [sub_pos, div_lt_div_iff₀ hn_pos (by norm_num)]
      linarith
    calc ((45 : ℝ) / 128 - 45 / (n : ℝ)) * (Nat.choose n 5 : ℝ)
        ≤ ((45 : ℝ) / 128 - 45 / (n : ℝ)) * ((n : ℝ) ^ 5 / 120) := by
          refine mul_le_mul_of_nonneg_left ?_ hpos_coeff.le
          linarith
      _ = (3 / 1024 : ℝ) * ((n : ℝ) ^ 5 - 128 * (n : ℝ) ^ 4) := by
          field_simp [hn_pos.ne']
          ring
      _ ≤ (3 / 1024 : ℝ) * ((n : ℝ) - 19) ^ 5 := by
          linarith
      _ = 3 * (((n : ℝ) - 19) / 4) ^ 5 := by ring
      _ ≤ 3 * ((q : ℝ) - 4) ^ 5 := by linarith
      _ ≤ 3 * (120 * (Nat.choose q 5 : ℝ)) := by linarith
      _ = 360 * (Nat.choose q 5 : ℝ) := by ring

theorem maxEdgeInducibilityDensity_55_ge {n : ℕ} (hn : 20 ≤ n) :
    (45 : ℝ) / 128 - 45 / (n : ℝ) ≤ maxEdgeInducibilityDensity 5 5 n :=
  (blowupGraph_density_ge hn).trans (edgeInducibilityDensity_le_max 5 5 (blowupGraph n))

end TruthMines.EdgeInducibility55
