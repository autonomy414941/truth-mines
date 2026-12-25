module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import TruthMines.Results.ErdosMatchingNearPerfect.OrbitCompletions

/-!
# Exponential load summation for k >= 5 and explicit quadratic-threshold near-perfect clique window.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ErdosMatchingNearPerfect

open scoped BigOperators

/-! ## General `k ≥ 5` Exponential Summation and Explicit Quadratic Window -/

lemma pow_sub_le_descFactorial :
    ∀ (n m : ℕ), m ≤ n → (n - m + 1) ^ m ≤ n.descFactorial m
  | _, 0, _ => by simp
  | n, m + 1, hmn => by
      rw [Nat.descFactorial_succ, pow_succ']
      have hm_le : m ≤ n := by omega
      have hIH := pow_sub_le_descFactorial n m hm_le
      have hBase : (n - (m + 1) + 1) ^ m ≤ (n - m + 1) ^ m :=
        Nat.pow_le_pow_left (by omega) m
      have hFac : n - (m + 1) + 1 = n - m := by omega
      rw [hFac] at hBase ⊢
      exact Nat.mul_le_mul_left (n - m) (hBase.trans hIH)

lemma choose_mul_factorial_le_pow (n m : ℕ) :
    n.choose m * m.factorial ≤ n ^ m := by
  rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n m

lemma boardWeight_le_exp_term {s k b c d : ℕ}
    (hd_lt : d < k) (hc_le_d : c ≤ d) (hks : k ≤ s) :
    let u : ℝ := ((s - k + 1 : ℕ) : ℝ)
    let q : ℝ := (b : ℝ) / u
    let j : ℕ := k - d
    let h : ℕ := d - c
    boardWeight s k b c d ≤
      q ^ j * ((k - c).factorial : ℝ) / ((j.factorial : ℝ) * u ^ h) := by
  intro u q j h
  have hu_nat_pos : 0 < s - k + 1 := by omega
  have hu_pos : 0 < u := by dsimp [u]; exact_mod_cast hu_nat_pos
  have hj_fac_pos : (0 : ℝ) < (j.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos j
  have hChoose_pos : (0 : ℝ) < ((s - c).choose (k - c) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hNum : (b.choose j : ℝ) * (j.factorial : ℝ) ≤ (b : ℝ) ^ j := by
    exact_mod_cast choose_mul_factorial_le_pow b j
  have hDenNat : (s - k + 1) ^ (k - c) ≤ (k - c).factorial * (s - c).choose (k - c) := by
    have h1 := pow_sub_le_descFactorial (s - c) (k - c) (by omega)
    have hsub : (s - c) - (k - c) + 1 = s - k + 1 := by omega
    rw [hsub, Nat.descFactorial_eq_factorial_mul_choose] at h1
    exact h1
  have hkc_eq : k - c = j + h := by dsimp [j, h]; omega
  have hDen : u ^ j * u ^ h ≤ ((k - c).factorial : ℝ) * ((s - c).choose (k - c) : ℝ) := by
    rw [← pow_add, ← hkc_eq]; dsimp [u]; exact_mod_cast hDenNat
  dsimp [boardWeight, q]
  rw [div_pow, div_le_div_iff₀ hChoose_pos (mul_pos hj_fac_pos (pow_pos hu_pos h))]
  have huj_ne : u ^ j ≠ 0 := ne_of_gt (pow_pos hu_pos j)
  calc
    (b.choose j : ℝ) * ((j.factorial : ℝ) * u ^ h)
        = ((b.choose j : ℝ) * (j.factorial : ℝ)) * u ^ h := by ring
    _ ≤ (b : ℝ) ^ j * u ^ h :=
        mul_le_mul_of_nonneg_right hNum (le_of_lt (pow_pos hu_pos h))
    _ = ((b : ℝ) ^ j / u ^ j) * (u ^ j * u ^ h) := by
        field_simp [huj_ne]
    _ ≤ ((b : ℝ) ^ j / u ^ j) * (((k - c).factorial : ℝ) * ((s - c).choose (k - c) : ℝ)) :=
        mul_le_mul_of_nonneg_left hDen (by positivity)
    _ = (b : ℝ) ^ j / u ^ j * ((k - c).factorial : ℝ) * ((s - c).choose (k - c) : ℝ) := by
        ring

lemma shortSet_card_bounds {k c d : ℕ}
    (hk : 2 ≤ k) (_hc_pos : 1 ≤ c) (hc_le_d : c ≤ d) (hd_lt : d < k) :
    (((ShortBoardSets k).filter (fun T => boardWidth k T = c ∧ T.card = d)).card ≤
      k.choose c * k ^ c * (k ^ 2).choose (d - c)) ∧
    (((ShortBoardSets k).filter (fun T => boardWidth k T = c ∧ T.card = d ∧ 0 < boardRes k T)).card ≤
      (k - 1) * (k.choose c * k ^ c) * (k ^ 2).choose (d - c - 1)) := by
  classical
  let h : ℕ := d - c
  let Pairs := ((Finset.univ : Finset (Fin k)).powersetCard c) ×ˢ
    (Finset.univ : Finset (Fin c → Fin k))
  have hPairsCard : Pairs.card = k.choose c * k ^ c := by
    dsimp [Pairs]
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  let AmbOf : Finset (Fin k) → Finset (BoardVert k) :=
    fun C => boardG0 k ∪ C.biUnion (boardBlock k)
  have hAmbCard_le : ∀ C ∈ (Finset.univ : Finset (Fin k)).powersetCard c,
      (AmbOf C).card ≤ k ^ 2 := by
    intro C hC
    have hCcard : C.card = c := (Finset.mem_powersetCard.mp hC).2
    calc
      (AmbOf C).card ≤ (boardG0 k).card + (C.biUnion (boardBlock k)).card :=
        Finset.card_union_le _ _
      _ ≤ (k - 1) + ∑ r ∈ C, (boardBlock k r).card :=
        Nat.add_le_add (le_of_eq (boardG0_card k)) Finset.card_biUnion_le
      _ = (k - 1) + c * k := by
        simp_rw [boardBlock_card]
        rw [Finset.sum_const, hCcard, smul_eq_mul]
      _ ≤ k ^ 2 := by
        have hc_km1 : c ≤ k - 1 := by omega
        have h1 : c * k ≤ (k - 1) * k := Nat.mul_le_mul_right k hc_km1
        have h2 : (k - 1) + (k - 1) * k = k * k - 1 := by
          rcases k with _ | k'
          · omega
          · simp [Nat.succ_mul]; omega
        rw [pow_two]; omega
  -- Helper extracting (C_T, μ_T) for any T with boardWidth k T = c
  have hExtract : ∀ T : Finset (BoardVert k), boardWidth k T = c →
      ∃ p ∈ Pairs, ∃ M : Finset (BoardVert k),
        (∃ hC : p.1.card = c,
          M = Finset.univ.image (fun idx : Fin c =>
            (Sum.inr (p.1.orderEmbOfFin hC idx, p.2 idx) : BoardVert k))) ∧
        M ⊆ T ∧ M.card = c ∧ Disjoint M (boardG0 k) ∧ T ⊆ AmbOf p.1 := by
    intro T hWc
    let CT := Finset.univ.filter (fun r : Fin k => (T ∩ boardBlock k r).Nonempty)
    have hCTcard : CT.card = c := hWc
    have hCTmem : CT ∈ (Finset.univ : Finset (Fin k)).powersetCard c :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hCTcard⟩
    let emb := CT.orderEmbOfFin hCTcard
    have hExY : ∀ idx : Fin c, ∃ y : Fin k, (Sum.inr (emb idx, y) : BoardVert k) ∈ T := by
      intro idx
      have hrCT : emb idx ∈ CT := Finset.orderEmbOfFin_mem CT hCTcard idx
      rcases (Finset.mem_filter.mp hrCT).2 with ⟨u, hu⟩
      rcases Finset.mem_inter.mp hu with ⟨huT, huB⟩
      rcases Finset.mem_image.mp huB with ⟨y, _, rfl⟩
      exact ⟨y, huT⟩
    choose μ hμ using hExY
    let M : Finset (BoardVert k) :=
      Finset.univ.image (fun idx : Fin c => (Sum.inr (emb idx, μ idx) : BoardVert k))
    have hMinj : Function.Injective
        (fun idx : Fin c => (Sum.inr (emb idx, μ idx) : BoardVert k)) := by
      intro i₁ i₂ hEq
      exact emb.injective (Prod.mk.inj (Sum.inr.inj hEq)).1
    have hMcard : M.card = c := by
      dsimp [M]; rw [Finset.card_image_of_injective _ hMinj, Finset.card_univ, Fintype.card_fin]
    have hMsubT : M ⊆ T := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨idx, _, rfl⟩
      exact hμ idx
    have hMdisjG0 : Disjoint M (boardG0 k) := by
      rw [Finset.disjoint_left]
      intro u huM huG0
      rcases Finset.mem_image.mp huM with ⟨idx, _, rfl⟩
      rcases Finset.mem_image.mp huG0 with ⟨x, _, hEq⟩; cases hEq
    have hTsubAmb : T ⊆ AmbOf CT := by
      intro u huT
      cases u with
      | inl x =>
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      | inr ry =>
        have hrCT : ry.1 ∈ CT := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ ry.1, ⟨Sum.inr ry, ?_⟩⟩
          exact Finset.mem_inter.mpr ⟨huT, Finset.mem_image_of_mem _ (Finset.mem_univ ry.2)⟩
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨ry.1, hrCT, Finset.mem_image_of_mem _ (Finset.mem_univ ry.2)⟩)
    refine ⟨(CT, μ), Finset.mem_product.mpr ⟨hCTmem, Finset.mem_univ μ⟩, M,
      ⟨hCTcard, rfl⟩, hMsubT, hMcard, hMdisjG0, hTsubAmb⟩
  constructor
  · -- Bound 1: all short sets with width c and card d
    let cover1 : Finset (Fin k) × (Fin c → Fin k) → Finset (Finset (BoardVert k)) := fun p =>
      if hC : p.1.card = c then
        let M := Finset.univ.image (fun idx : Fin c =>
          (Sum.inr (p.1.orderEmbOfFin hC idx, p.2 idx) : BoardVert k))
        ((AmbOf p.1).powersetCard h).image (fun R => R ∪ M)
      else ∅
    have hSub1 :
        (ShortBoardSets k).filter (fun T => boardWidth k T = c ∧ T.card = d) ⊆
          Pairs.biUnion cover1 := by
      intro T hT
      rcases Finset.mem_filter.mp hT with ⟨_, hWc, hTd⟩
      obtain ⟨p, hpPairs, M, ⟨hC, hMeq⟩, hMsubT, hMcard, _, hTsubAmb⟩ := hExtract T hWc
      refine Finset.mem_biUnion.mpr ⟨p, hpPairs, ?_⟩
      dsimp [cover1]
      rw [dite_eq_left hC, ← hMeq]
      let R := T \ M
      have hRcard : R.card = h := by
        have h1 := Finset.card_sdiff_add_card_inter T M
        rw [Finset.inter_eq_right.mpr hMsubT, hTd, hMcard] at h1
        dsimp [h, R]; omega
      have hRsub : R ⊆ AmbOf p.1 := Finset.sdiff_subset.trans hTsubAmb
      exact Finset.mem_image.mpr
        ⟨R, Finset.mem_powersetCard.mpr ⟨hRsub, hRcard⟩, Finset.sdiff_union_of_subset hMsubT⟩
    calc
      ((ShortBoardSets k).filter (fun T => boardWidth k T = c ∧ T.card = d)).card
          ≤ (Pairs.biUnion cover1).card := Finset.card_le_card hSub1
      _ ≤ ∑ p ∈ Pairs, (cover1 p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Pairs, (k ^ 2).choose h := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hCmem : p.1 ∈ (Finset.univ : Finset (Fin k)).powersetCard c :=
            (Finset.mem_product.mp hp).1
          have hC : p.1.card = c := (Finset.mem_powersetCard.mp hCmem).2
          dsimp [cover1]
          rw [dite_eq_left hC]
          calc
            (((AmbOf p.1).powersetCard h).image _).card
                ≤ ((AmbOf p.1).powersetCard h).card := Finset.card_image_le
            _ = (AmbOf p.1).card.choose h := Finset.card_powersetCard h (AmbOf p.1)
            _ ≤ (k ^ 2).choose h := Nat.choose_le_choose h (hAmbCard_le p.1 hCmem)
      _ = k.choose c * k ^ c * (k ^ 2).choose h := by
          rw [Finset.sum_const, hPairsCard, smul_eq_mul]
  · -- Bound 2: short sets with width c, card d, and 0 < boardRes k T
    let Triples := (Finset.univ : Finset (Fin (k - 1))) ×ˢ Pairs
    have hTriplesCard : Triples.card = (k - 1) * (k.choose c * k ^ c) := by
      dsimp [Triples]
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hPairsCard]
    let cover2 : Fin (k - 1) × (Finset (Fin k) × (Fin c → Fin k)) →
        Finset (Finset (BoardVert k)) := fun q =>
      if hC : q.2.1.card = c then
        let M := insert (Sum.inl q.1)
          (Finset.univ.image (fun idx : Fin c =>
            (Sum.inr (q.2.1.orderEmbOfFin hC idx, q.2.2 idx) : BoardVert k)))
        ((AmbOf q.2.1).powersetCard (h - 1)).image (fun R => R ∪ M)
      else ∅
    have hSub2 :
        (ShortBoardSets k).filter (fun T => boardWidth k T = c ∧ T.card = d ∧ 0 < boardRes k T) ⊆
          Triples.biUnion cover2 := by
      intro T hT
      rcases Finset.mem_filter.mp hT with ⟨_, hWc, hTd, hResPos⟩
      obtain ⟨p, hpPairs, M₀, ⟨hC, hM₀eq⟩, hM₀subT, hM₀card, hM₀disjG0, hTsubAmb⟩ :=
        hExtract T hWc
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hResPos
      rcases Finset.mem_inter.mp hu₀ with ⟨hu₀T, hu₀G⟩
      rcases Finset.mem_image.mp hu₀G with ⟨g₀, _, rfl⟩
      have hg₀NotM₀ : (Sum.inl g₀ : BoardVert k) ∉ M₀ :=
        Finset.disjoint_right.mp hM₀disjG0 (Finset.mem_image_of_mem _ (Finset.mem_univ g₀))
      let M := insert (Sum.inl g₀) M₀
      have hMcard : M.card = c + 1 := by
        dsimp [M]; rw [Finset.card_insert_of_notMem hg₀NotM₀, hM₀card]
      have hMsubT : M ⊆ T := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huM₀
        · exact hu₀T
        · exact hM₀subT huM₀
      have hc1_le_d : c + 1 ≤ d := by
        have := Finset.card_le_card hMsubT
        omega
      refine Finset.mem_biUnion.mpr ⟨(g₀, p),
        Finset.mem_product.mpr ⟨Finset.mem_univ g₀, hpPairs⟩, ?_⟩
      dsimp [cover2]
      rw [dite_eq_left hC, ← hM₀eq]
      let R := T \ M
      have hRcard : R.card = h - 1 := by
        have h1 := Finset.card_sdiff_add_card_inter T M
        rw [Finset.inter_eq_right.mpr hMsubT, hTd, hMcard] at h1
        dsimp [h, R]; omega
      have hRsub : R ⊆ AmbOf p.1 := Finset.sdiff_subset.trans hTsubAmb
      exact Finset.mem_image.mpr
        ⟨R, Finset.mem_powersetCard.mpr ⟨hRsub, hRcard⟩, Finset.sdiff_union_of_subset hMsubT⟩
    calc
      ((ShortBoardSets k).filter
          (fun T => boardWidth k T = c ∧ T.card = d ∧ 0 < boardRes k T)).card
          ≤ (Triples.biUnion cover2).card := Finset.card_le_card hSub2
      _ ≤ ∑ q ∈ Triples, (cover2 q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Triples, (k ^ 2).choose (h - 1) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hCmem : q.2.1 ∈ (Finset.univ : Finset (Fin k)).powersetCard c :=
            (Finset.mem_product.mp (Finset.mem_product.mp hq).2).1
          have hC : q.2.1.card = c := (Finset.mem_powersetCard.mp hCmem).2
          dsimp [cover2]
          rw [dite_eq_left hC]
          calc
            (((AmbOf q.2.1).powersetCard (h - 1)).image _).card
                ≤ ((AmbOf q.2.1).powersetCard (h - 1)).card := Finset.card_image_le
            _ = (AmbOf q.2.1).card.choose (h - 1) := Finset.card_powersetCard (h - 1) (AmbOf q.2.1)
            _ ≤ (k ^ 2).choose (h - 1) := Nat.choose_le_choose (h - 1) (hAmbCard_le q.2.1 hCmem)
      _ = (k - 1) * (k.choose c * k ^ c) * (k ^ 2).choose (h - 1) := by
          rw [Finset.sum_const, hTriplesCard, smul_eq_mul]

lemma sum_Icc_one_le_exp_sub_one {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, q ^ j / (j.factorial : ℝ) ≤ Real.exp q - 1 := by
  have hRange := Real.sum_le_exp_of_nonneg hq (k + 1)
  have hSplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hNot0 : (0 : ℕ) ∉ Finset.Icc 1 k := by simp
  rw [hSplit, Finset.sum_insert hNot0] at hRange
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hRange
  linarith

lemma prod_exp_sum_bound {q a : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (k m : ℕ) :
    ∑ p ∈ Finset.Icc 1 k ×ˢ Finset.range m,
        (q ^ p.1 / (p.1.factorial : ℝ)) * (a ^ p.2 / (p.2.factorial : ℝ)) ≤
      (Real.exp q - 1) * Real.exp a := by
  rw [Finset.sum_product]
  have hInner : ∀ j ∈ Finset.Icc 1 k,
      ∑ h ∈ Finset.range m, (q ^ j / (j.factorial : ℝ)) * (a ^ h / (h.factorial : ℝ)) =
        (q ^ j / (j.factorial : ℝ)) * ∑ h ∈ Finset.range m, (a ^ h / (h.factorial : ℝ)) := by
    intro j _; rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl hInner, ← Finset.sum_mul]
  have h1 := sum_Icc_one_le_exp_sub_one hq k
  have h2 := Real.sum_le_exp_of_nonneg ha m
  have h1_nonneg : 0 ≤ ∑ j ∈ Finset.Icc 1 k, q ^ j / (j.factorial : ℝ) :=
    Finset.sum_nonneg fun j _ => by positivity
  have hexp_nonneg : 0 ≤ Real.exp a := le_of_lt (Real.exp_pos a)
  calc
    (∑ j ∈ Finset.Icc 1 k, q ^ j / (j.factorial : ℝ)) *
        (∑ h ∈ Finset.range m, a ^ h / (h.factorial : ℝ))
        ≤ (∑ j ∈ Finset.Icc 1 k, q ^ j / (j.factorial : ℝ)) * Real.exp a :=
          mul_le_mul_of_nonneg_left h2 h1_nonneg
    _ ≤ (Real.exp q - 1) * Real.exp a :=
          mul_le_mul_of_nonneg_right h1 hexp_nonneg

lemma valid_loads_of_exp_bound
    {k s b : ℕ} (hk : 5 ≤ k) (hks : k ≤ s) (_hb : 1 ≤ b)
    (hexp :
      (k : ℝ) * (Real.exp ((b : ℝ) / ((s - k + 1 : ℕ) : ℝ)) - 1) *
        Real.exp (((k ^ 2 : ℕ) : ℝ) / ((s - k + 1 : ℕ) : ℝ)) ≤ 1) :
    HasValidBoardLoads k s b := by
  classical
  let u_nat : ℕ := s - k + 1
  let u : ℝ := (u_nat : ℝ)
  let q : ℝ := (b : ℝ) / u
  let a : ℝ := ((k ^ 2 : ℕ) : ℝ) / u
  let E : ℝ := (Real.exp q - 1) * Real.exp a
  have hu_pos : 0 < u := by
    have : 0 < u_nat := by dsimp [u_nat]; omega
    dsimp [u]; exact_mod_cast this
  have hq_nonneg : 0 ≤ q := by dsimp [q]; positivity
  have ha_nonneg : 0 ≤ a := by dsimp [a]; positivity
  have hkE : (k : ℝ) * E ≤ 1 := by simpa [E, q, a, u, u_nat, mul_assoc] using hexp
  have hE_nonneg : 0 ≤ E := by
    have h1 : 1 ≤ Real.exp q := by
      have := Real.add_one_le_exp q; linarith
    have h2 : 0 ≤ Real.exp a := le_of_lt (Real.exp_pos a)
    exact mul_nonneg (by linarith) h2
  -- Valid parameter pairs (c, d) with 1 ≤ c ≤ d < k
  let CD := (Finset.Icc 1 (k - 1) ×ˢ Finset.Icc 1 (k - 1)).filter (fun p => p.1 ≤ p.2)
  have hWidthLeCard : ∀ T : Finset (BoardVert k), boardWidth k T ≤ T.card := by
    intro T
    rw [card_eq_res_add_sum_blocks k T]
    dsimp [boardWidth]
    have h1 : (Finset.univ.filter (fun r : Fin k => (T ∩ boardBlock k r).Nonempty)).card ≤
        ∑ r : Fin k, (T ∩ boardBlock k r).card := by
      calc
        (Finset.univ.filter (fun r : Fin k => (T ∩ boardBlock k r).Nonempty)).card
            = ∑ _r ∈ Finset.univ.filter (fun r : Fin k => (T ∩ boardBlock k r).Nonempty), 1 := by
              simp
        _ ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin k => (T ∩ boardBlock k r).Nonempty),
              (T ∩ boardBlock k r).card :=
            Finset.sum_le_sum fun r hr => Finset.card_pos.mpr (Finset.mem_filter.mp hr).2
        _ ≤ ∑ r : Fin k, (T ∩ boardBlock k r).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  have hPartitionCD : ∀ g : Finset (BoardVert k) → ℝ,
      ∑ T ∈ ShortBoardSets k, g T =
        ∑ p ∈ CD, ∑ T ∈ (ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2),
          g T := by
    intro g
    have hDisjCD : (CD : Set (ℕ × ℕ)).PairwiseDisjoint
        (fun p => (ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2)) := by
      intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro T h1 h2
      rcases Finset.mem_filter.mp h1 with ⟨_, hc1, hd1⟩
      rcases Finset.mem_filter.mp h2 with ⟨_, hc2, hd2⟩
      exact hne (Prod.ext (hc1.symm.trans hc2) (hd1.symm.trans hd2))
    have hUnionCD :
        CD.biUnion (fun p => (ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2)) =
          ShortBoardSets k := by
      ext T
      simp only [Finset.mem_biUnion, Finset.mem_filter, CD, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨_, _, hTS, _, _⟩; exact hTS
      · intro hTS
        rcases Finset.mem_filter.mp hTS with ⟨_, hd_lt, hc_pos⟩
        have hc_le_d := hWidthLeCard T
        exact ⟨(boardWidth k T, T.card),
          ⟨⟨⟨hc_pos, by omega⟩, ⟨by omega, by omega⟩⟩, hc_le_d⟩,
          hTS, rfl, rfl⟩
    rw [← Finset.sum_biUnion hDisjCD, hUnionCD]
  -- Combinatorial factorial-binomial inequality: (k.choose c * (k - c)!) * k^c * ((k^2).choose m * m!) ≤ k^k * (k^2)^m
  have hCombProd : ∀ (c m : ℕ), c ≤ k →
      ((k.choose c : ℝ) * ((k - c).factorial : ℝ)) * ((k : ℝ) ^ c) *
        (((k ^ 2).choose m : ℝ) * (m.factorial : ℝ)) ≤
      ((k ^ k : ℕ) : ℝ) * (((k ^ 2 : ℕ) : ℝ) ^ m) := by
    intro c m hck
    have hNat :
        (k.choose c * (k - c).factorial) * k ^ c * ((k ^ 2).choose m * m.factorial) ≤
          k ^ k * (k ^ 2) ^ m := by
      have h1 : k.choose c * (k - c).factorial ≤ k ^ (k - c) := by
        have hEq : k.choose c = k.choose (k - c) := (Nat.choose_symm hck).symm
        rw [hEq]
        exact choose_mul_factorial_le_pow k (k - c)
      have h2 : (k ^ 2).choose m * m.factorial ≤ (k ^ 2) ^ m :=
        choose_mul_factorial_le_pow (k ^ 2) m
      calc
        (k.choose c * (k - c).factorial) * k ^ c * ((k ^ 2).choose m * m.factorial)
            ≤ (k ^ (k - c) * k ^ c) * (k ^ 2) ^ m :=
              Nat.mul_le_mul (Nat.mul_le_mul_right (k ^ c) h1) h2
        _ = k ^ k * (k ^ 2) ^ m := by
              rw [← pow_add, Nat.sub_add_cancel hck]
    exact_mod_cast hNat
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 0 < k - 1 := by omega
    exact_mod_cast this
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Type F total charge bound
    have hCoefF_le : ∀ T ∈ ShortBoardSets k, coefF k T ≤ (k : ℝ) := by
      intro T _
      dsimp [coefF]
      split_ifs with hz
      · have hz_le : boardRes k T ≤ k - 1 :=
          (Finset.card_le_card Finset.inter_subset_right).trans_eq (boardG0_card k)
        have : boardRes k T + 1 ≤ k := by omega
        exact_mod_cast this
      · have hle : ((k - 1 - (T.card - boardWidth k T) : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le (k - 1) (T.card - boardWidth k T)
        calc
          ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * (((k - 1 - (T.card - boardWidth k T) : ℕ)) : ℝ)
              ≤ ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * ((k - 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hle (by positivity)
          _ = (k : ℝ) := div_mul_cancel₀ _ (ne_of_gt hk1_pos)
    have hStep1 :
        ∑ T ∈ ShortBoardSets k, boardWeight s k b (boardWidth k T) T.card * coefF k T ≤
          (k : ℝ) * ∑ p ∈ CD,
            (((ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2)).card : ℝ) *
              boardWeight s k b p.1 p.2 := by
      calc
        ∑ T ∈ ShortBoardSets k, boardWeight s k b (boardWidth k T) T.card * coefF k T
            ≤ ∑ T ∈ ShortBoardSets k, boardWeight s k b (boardWidth k T) T.card * (k : ℝ) := by
              refine Finset.sum_le_sum fun T hT =>
                mul_le_mul_of_nonneg_left (hCoefF_le T hT)
                  (boardWeight_nonneg s k b (boardWidth k T) T.card)
        _ = (k : ℝ) * ∑ T ∈ ShortBoardSets k, boardWeight s k b (boardWidth k T) T.card := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by ring
        _ = (k : ℝ) * ∑ p ∈ CD,
              (((ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2)).card : ℝ) *
                boardWeight s k b p.1 p.2 := by
              rw [hPartitionCD (fun T => boardWeight s k b (boardWidth k T) T.card)]
              congr 1
              refine Finset.sum_congr rfl fun p _ => ?_
              have hC : ∀ T ∈ (ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2),
                  boardWeight s k b (boardWidth k T) T.card = boardWeight s k b p.1 p.2 := by
                intro T hT
                rcases Finset.mem_filter.mp hT with ⟨_, hc, hd⟩
                rw [hc, hd]
              rw [Finset.sum_congr rfl hC, Finset.sum_const, nsmul_eq_mul]
    have hTermBound : ∀ p ∈ CD,
        (((ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2)).card : ℝ) *
            boardWeight s k b p.1 p.2 ≤
          ((k ^ k : ℕ) : ℝ) *
            ((q ^ (k - p.2) / ((k - p.2).factorial : ℝ)) *
             (a ^ (p.2 - p.1) / ((p.2 - p.1).factorial : ℝ))) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hProd, hc_le_d⟩
      rcases Finset.mem_product.mp hProd with ⟨hcIcc, hdIcc⟩
      have hc_pos : 1 ≤ p.1 := (Finset.mem_Icc.mp hcIcc).1
      have hd_lt : p.2 < k := by have := (Finset.mem_Icc.mp hdIcc).2; omega
      have hCardLe :
          (((ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2)).card : ℝ) ≤
            (k.choose p.1 : ℝ) * ((k : ℝ) ^ p.1) * ((k ^ 2).choose (p.2 - p.1) : ℝ) := by
        exact_mod_cast (shortSet_card_bounds (by omega) hc_pos hc_le_d hd_lt).1
      have hWtLe := boardWeight_le_exp_term (b := b) hd_lt hc_le_d hks
      dsimp only at hWtLe
      let j := k - p.2
      let h := p.2 - p.1
      have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hh_ne : (h.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)
      have huh_ne : u ^ h ≠ 0 := ne_of_gt (pow_pos hu_pos h)
      calc
        (((ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2)).card : ℝ) *
            boardWeight s k b p.1 p.2
            ≤ ((k.choose p.1 : ℝ) * ((k : ℝ) ^ p.1) * ((k ^ 2).choose h : ℝ)) *
                (q ^ j * ((k - p.1).factorial : ℝ) / ((j.factorial : ℝ) * u ^ h)) :=
              mul_le_mul hCardLe hWtLe (boardWeight_nonneg s k b p.1 p.2) (by positivity)
        _ = (((k.choose p.1 : ℝ) * ((k - p.1).factorial : ℝ)) * ((k : ℝ) ^ p.1) *
              (((k ^ 2).choose h : ℝ) * (h.factorial : ℝ))) *
              (q ^ j / ((j.factorial : ℝ) * (h.factorial : ℝ) * u ^ h)) := by
              field_simp [hj_ne, hh_ne, huh_ne]
        _ ≤ (((k ^ k : ℕ) : ℝ) * (((k ^ 2 : ℕ) : ℝ) ^ h)) *
              (q ^ j / ((j.factorial : ℝ) * (h.factorial : ℝ) * u ^ h)) :=
              mul_le_mul_of_nonneg_right (hCombProd p.1 h (by omega)) (by positivity)
        _ = ((k ^ k : ℕ) : ℝ) *
              ((q ^ j / (j.factorial : ℝ)) * (a ^ h / (h.factorial : ℝ))) := by
              change _ = ((k ^ k : ℕ) : ℝ) * ((q ^ j / (j.factorial : ℝ)) * ((((k ^ 2 : ℕ) : ℝ) / u) ^ h / (h.factorial : ℝ)))
              rw [div_pow]
              field_simp [hj_ne, hh_ne, huh_ne]
              rw [div_pow, mul_div_cancel₀ _ huh_ne]
    -- Inject CD into Finset.Icc 1 k ×ˢ Finset.range k via p ↦ (k - p.2, p.2 - p.1)
    let toJH : ℕ × ℕ → ℕ × ℕ := fun p => (k - p.2, p.2 - p.1)
    have hInjJH : Set.InjOn toJH (CD : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ hEq
      have hc1 : p₁.1 ≤ p₁.2 := (Finset.mem_filter.mp hp₁).2
      have hd1 : p₁.2 ≤ k - 1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2).2
      have hc2 : p₂.1 ≤ p₂.2 := (Finset.mem_filter.mp hp₂).2
      have hd2 : p₂.2 ≤ k - 1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2).2
      have hjEq : k - p₁.2 = k - p₂.2 := congrArg Prod.fst hEq
      have hhEq : p₁.2 - p₁.1 = p₂.2 - p₂.1 := congrArg Prod.snd hEq
      exact Prod.ext (by omega) (by omega)
    have hMapJH : CD.image toJH ⊆ Finset.Icc 1 k ×ˢ Finset.range k := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hProd, hc_le_d⟩
      rcases Finset.mem_product.mp hProd with ⟨hcIcc, hdIcc⟩
      have hd1 := (Finset.mem_Icc.mp hdIcc).1
      have hd2 := (Finset.mem_Icc.mp hdIcc).2
      have hc1 := (Finset.mem_Icc.mp hcIcc).1
      dsimp only [toJH]
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_range.mpr (by omega)⟩
    have hSumCD :
        ∑ p ∈ CD,
            (((ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2)).card : ℝ) *
              boardWeight s k b p.1 p.2 ≤
          ((k ^ k : ℕ) : ℝ) * E := by
      calc
        ∑ p ∈ CD,
            (((ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2)).card : ℝ) *
              boardWeight s k b p.1 p.2
            ≤ ∑ p ∈ CD,
                ((k ^ k : ℕ) : ℝ) *
                  ((q ^ (toJH p).1 / ((toJH p).1.factorial : ℝ)) *
                   (a ^ (toJH p).2 / ((toJH p).2.factorial : ℝ))) :=
              Finset.sum_le_sum hTermBound
        _ = ((k ^ k : ℕ) : ℝ) *
              ∑ x ∈ CD.image toJH,
                (q ^ x.1 / (x.1.factorial : ℝ)) * (a ^ x.2 / (x.2.factorial : ℝ)) := by
              rw [Finset.sum_image hInjJH, Finset.mul_sum]
        _ ≤ ((k ^ k : ℕ) : ℝ) *
              ∑ x ∈ Finset.Icc 1 k ×ˢ Finset.range k,
                (q ^ x.1 / (x.1.factorial : ℝ)) * (a ^ x.2 / (x.2.factorial : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact Finset.sum_le_sum_of_subset_of_nonneg hMapJH fun x _ _ => by positivity
        _ ≤ ((k ^ k : ℕ) : ℝ) * E :=
              mul_le_mul_of_nonneg_left (prod_exp_sum_bound hq_nonneg ha_nonneg k k) (by positivity)
    calc
      ∑ T ∈ ShortBoardSets k, boardWeight s k b (boardWidth k T) T.card * coefF k T
          ≤ (k : ℝ) * (((k ^ k : ℕ) : ℝ) * E) :=
            hStep1.trans (mul_le_mul_of_nonneg_left hSumCD (by positivity))
      _ = ((k ^ k : ℕ) : ℝ) * ((k : ℝ) * E) := by ring
      _ ≤ ((k ^ k : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hkE (by positivity)
      _ = ((k ^ k : ℕ) : ℝ) := mul_one _
  · -- 2. Type J total charge bound
    let CD_pos := CD.filter (fun p => p.1 + 1 ≤ p.2)
    have hResImpSurplus : ∀ T : Finset (BoardVert k), 0 < boardRes k T →
        boardWidth k T + 1 ≤ T.card := by
      intro T hRes
      rw [card_eq_res_add_sum_blocks k T]
      dsimp [boardWidth]
      have h1 : (Finset.univ.filter (fun r : Fin k => (T ∩ boardBlock k r).Nonempty)).card ≤
          ∑ r : Fin k, (T ∩ boardBlock k r).card := by
        calc
          (Finset.univ.filter (fun r : Fin k => (T ∩ boardBlock k r).Nonempty)).card
              = ∑ _r ∈ Finset.univ.filter (fun r : Fin k => (T ∩ boardBlock k r).Nonempty), 1 := by
                simp
          _ ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin k => (T ∩ boardBlock k r).Nonempty),
                (T ∩ boardBlock k r).card :=
              Finset.sum_le_sum fun r hr => Finset.card_pos.mpr (Finset.mem_filter.mp hr).2
          _ ≤ ∑ r : Fin k, (T ∩ boardBlock k r).card :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      omega
    have hStepJ :
        ∑ T ∈ ShortBoardSets k, boardWeight s k b (boardWidth k T) T.card * coefJ k T ≤
          (k : ℝ) * ∑ p ∈ CD_pos,
            (((ShortBoardSets k).filter
              (fun T => boardWidth k T = p.1 ∧ T.card = p.2 ∧ 0 < boardRes k T)).card : ℝ) *
              boardWeight s k b p.1 p.2 := by
      rw [hPartitionCD (fun T => boardWeight s k b (boardWidth k T) T.card * coefJ k T)]
      -- Drop p ∉ CD_pos since 0 < boardRes k T implies p.1 + 1 ≤ p.2
      have hZeroOut : ∀ p ∈ CD, p ∉ CD_pos →
          ∑ T ∈ (ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2),
            boardWeight s k b (boardWidth k T) T.card * coefJ k T = 0 := by
        intro p hpCD hpNot
        refine Finset.sum_eq_zero fun T hT => ?_
        rcases Finset.mem_filter.mp hT with ⟨_, hc, hd⟩
        dsimp [coefJ]
        split_ifs with hz
        · exfalso
          have := hResImpSurplus T hz
          rw [hc, hd] at this
          exact hpNot (Finset.mem_filter.mpr ⟨hpCD, this⟩)
        · ring
      rw [← Finset.sum_filter_add_sum_filter_not CD (fun p => p.1 + 1 ≤ p.2)]
      have hOut0 : ∑ p ∈ CD.filter (fun p => ¬ p.1 + 1 ≤ p.2),
          ∑ T ∈ (ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2),
            boardWeight s k b (boardWidth k T) T.card * coefJ k T = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        rcases Finset.mem_filter.mp hp with ⟨hpCD, hnot⟩
        exact hZeroOut p hpCD (fun h => hnot (Finset.mem_filter.mp h).2)
      change ∑ p ∈ CD_pos, _ + _ ≤ _
      rw [hOut0, add_zero, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [← Finset.sum_filter_add_sum_filter_not
        ((ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2))
        (fun T => 0 < boardRes k T)]
      have hZ0 : ∑ T ∈ ((ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2)).filter
            (fun T => ¬ 0 < boardRes k T),
          boardWeight s k b (boardWidth k T) T.card * coefJ k T = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        have hnot := (Finset.mem_filter.mp hT).2
        dsimp [coefJ]; rw [ite_eq_right hnot, mul_zero]
      rw [hZ0, add_zero]
      have hFiltMerge :
          ((ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2)).filter
            (fun T => 0 < boardRes k T) =
          (ShortBoardSets k).filter
            (fun T => boardWidth k T = p.1 ∧ T.card = p.2 ∧ 0 < boardRes k T) := by
        ext T; simp only [Finset.mem_filter]; tauto
      rw [hFiltMerge]
      calc
        ∑ T ∈ (ShortBoardSets k).filter
              (fun T => boardWidth k T = p.1 ∧ T.card = p.2 ∧ 0 < boardRes k T),
            boardWeight s k b (boardWidth k T) T.card * coefJ k T
            ≤ ∑ _T ∈ (ShortBoardSets k).filter
                  (fun T => boardWidth k T = p.1 ∧ T.card = p.2 ∧ 0 < boardRes k T),
                boardWeight s k b p.1 p.2 * (k : ℝ) := by
              refine Finset.sum_le_sum fun T hT => ?_
              rcases Finset.mem_filter.mp hT with ⟨_, hc, hd, hz⟩
              rw [hc, hd]
              refine mul_le_mul_of_nonneg_left ?_ (boardWeight_nonneg s k b p.1 p.2)
              dsimp [coefJ]; rw [ite_eq_left hz]
              have : k - 1 - boardRes k T ≤ k := by omega
              exact_mod_cast this
        _ = (k : ℝ) *
              ((((ShortBoardSets k).filter
                (fun T => boardWidth k T = p.1 ∧ T.card = p.2 ∧ 0 < boardRes k T)).card : ℝ) *
                boardWeight s k b p.1 p.2) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hTermJ : ∀ p ∈ CD_pos,
        (((ShortBoardSets k).filter
            (fun T => boardWidth k T = p.1 ∧ T.card = p.2 ∧ 0 < boardRes k T)).card : ℝ) *
            boardWeight s k b p.1 p.2 ≤
          ((((k - 1) * k ^ k : ℕ) : ℝ) / u) *
            ((q ^ (k - p.2) / ((k - p.2).factorial : ℝ)) *
             (a ^ (p.2 - p.1 - 1) / ((p.2 - p.1 - 1).factorial : ℝ))) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpCD, hc1_le_d⟩
      rcases Finset.mem_filter.mp hpCD with ⟨hProd, hc_le_d⟩
      rcases Finset.mem_product.mp hProd with ⟨hcIcc, hdIcc⟩
      have hc_pos : 1 ≤ p.1 := (Finset.mem_Icc.mp hcIcc).1
      have hd_lt : p.2 < k := by have := (Finset.mem_Icc.mp hdIcc).2; omega
      have hCardLe :
          (((ShortBoardSets k).filter
              (fun T => boardWidth k T = p.1 ∧ T.card = p.2 ∧ 0 < boardRes k T)).card : ℝ) ≤
            ((k - 1 : ℕ) : ℝ) * ((k.choose p.1 : ℝ) * ((k : ℝ) ^ p.1)) *
              ((k ^ 2).choose (p.2 - p.1 - 1) : ℝ) := by
        exact_mod_cast (shortSet_card_bounds (by omega) hc_pos hc_le_d hd_lt).2
      have hWtLe := boardWeight_le_exp_term (b := b) hd_lt hc_le_d hks
      dsimp only at hWtLe
      let j := k - p.2
      let hm1 := p.2 - p.1 - 1
      have h_eq : p.2 - p.1 = hm1 + 1 := by dsimp [hm1]; omega
      rw [h_eq, pow_succ] at hWtLe
      have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hhm1_ne : (hm1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero hm1)
      have hu_ne : u ≠ 0 := ne_of_gt hu_pos
      have huh_ne : u ^ hm1 ≠ 0 := ne_of_gt (pow_pos hu_pos hm1)
      have hCastMul : (((k - 1) * k ^ k : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) * ((k ^ k : ℕ) : ℝ) := by
        push_cast; ring
      calc
        (((ShortBoardSets k).filter
            (fun T => boardWidth k T = p.1 ∧ T.card = p.2 ∧ 0 < boardRes k T)).card : ℝ) *
            boardWeight s k b p.1 p.2
            ≤ (((k - 1 : ℕ) : ℝ) * ((k.choose p.1 : ℝ) * ((k : ℝ) ^ p.1)) *
                ((k ^ 2).choose hm1 : ℝ)) *
                (q ^ j * ((k - p.1).factorial : ℝ) / ((j.factorial : ℝ) * (u ^ hm1 * u))) :=
              mul_le_mul hCardLe hWtLe (boardWeight_nonneg s k b p.1 p.2) (by positivity)
        _ = ((k - 1 : ℕ) : ℝ) *
              (((k.choose p.1 : ℝ) * ((k - p.1).factorial : ℝ)) * ((k : ℝ) ^ p.1) *
                (((k ^ 2).choose hm1 : ℝ) * (hm1.factorial : ℝ))) *
              (q ^ j / ((j.factorial : ℝ) * (hm1.factorial : ℝ) * u ^ hm1 * u)) := by
              field_simp [hj_ne, hhm1_ne, hu_ne, huh_ne]
        _ ≤ ((k - 1 : ℕ) : ℝ) * (((k ^ k : ℕ) : ℝ) * (((k ^ 2 : ℕ) : ℝ) ^ hm1)) *
              (q ^ j / ((j.factorial : ℝ) * (hm1.factorial : ℝ) * u ^ hm1 * u)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left (hCombProd p.1 hm1 (by omega)) (by positivity)
        _ = ((((k - 1) * k ^ k : ℕ) : ℝ) / u) *
              ((q ^ j / (j.factorial : ℝ)) * (a ^ hm1 / (hm1.factorial : ℝ))) := by
              rw [hCastMul]
              change _ = ((((k - 1 : ℕ) : ℝ) * ((k ^ k : ℕ) : ℝ)) / u) * ((q ^ j / (j.factorial : ℝ)) * ((((k ^ 2 : ℕ) : ℝ) / u) ^ hm1 / (hm1.factorial : ℝ)))
              rw [div_pow]
              field_simp [hj_ne, hhm1_ne, hu_ne, huh_ne]
              rw [div_pow, mul_div_cancel₀ _ huh_ne]
    let toJHm1 : ℕ × ℕ → ℕ × ℕ := fun p => (k - p.2, p.2 - p.1 - 1)
    have hInjJHm1 : Set.InjOn toJHm1 (CD_pos : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ hEq
      have hc1 : p₁.1 + 1 ≤ p₁.2 := (Finset.mem_filter.mp hp₁).2
      have hd1 : p₁.2 ≤ k - 1 :=
        (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).2).2
      have hc2 : p₂.1 + 1 ≤ p₂.2 := (Finset.mem_filter.mp hp₂).2
      have hd2 : p₂.2 ≤ k - 1 :=
        (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1).2).2
      have hjEq : k - p₁.2 = k - p₂.2 := congrArg Prod.fst hEq
      have hhEq : p₁.2 - p₁.1 - 1 = p₂.2 - p₂.1 - 1 := congrArg Prod.snd hEq
      exact Prod.ext (by omega) (by omega)
    have hMapJHm1 : CD_pos.image toJHm1 ⊆ Finset.Icc 1 k ×ˢ Finset.range k := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpCD, hc1_le_d⟩
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hpCD).1 with ⟨hcIcc, hdIcc⟩
      have hd1 := (Finset.mem_Icc.mp hdIcc).1
      have hd2 := (Finset.mem_Icc.mp hdIcc).2
      have hc1 := (Finset.mem_Icc.mp hcIcc).1
      dsimp only [toJHm1]
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_range.mpr (by omega)⟩
    have hSumCDpos :
        ∑ p ∈ CD_pos,
            (((ShortBoardSets k).filter
              (fun T => boardWidth k T = p.1 ∧ T.card = p.2 ∧ 0 < boardRes k T)).card : ℝ) *
              boardWeight s k b p.1 p.2 ≤
          ((((k - 1) * k ^ k : ℕ) : ℝ) / u) * E := by
      calc
        ∑ p ∈ CD_pos,
            (((ShortBoardSets k).filter
              (fun T => boardWidth k T = p.1 ∧ T.card = p.2 ∧ 0 < boardRes k T)).card : ℝ) *
              boardWeight s k b p.1 p.2
            ≤ ∑ p ∈ CD_pos,
                ((((k - 1) * k ^ k : ℕ) : ℝ) / u) *
                  ((q ^ (toJHm1 p).1 / ((toJHm1 p).1.factorial : ℝ)) *
                   (a ^ (toJHm1 p).2 / ((toJHm1 p).2.factorial : ℝ))) :=
              Finset.sum_le_sum hTermJ
        _ = ((((k - 1) * k ^ k : ℕ) : ℝ) / u) *
              ∑ x ∈ CD_pos.image toJHm1,
                (q ^ x.1 / (x.1.factorial : ℝ)) * (a ^ x.2 / (x.2.factorial : ℝ)) := by
              rw [Finset.sum_image hInjJHm1, Finset.mul_sum]
        _ ≤ ((((k - 1) * k ^ k : ℕ) : ℝ) / u) *
              ∑ x ∈ Finset.Icc 1 k ×ˢ Finset.range k,
                (q ^ x.1 / (x.1.factorial : ℝ)) * (a ^ x.2 / (x.2.factorial : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact Finset.sum_le_sum_of_subset_of_nonneg hMapJHm1 fun x _ _ => by positivity
        _ ≤ ((((k - 1) * k ^ k : ℕ) : ℝ) / u) * E :=
              mul_le_mul_of_nonneg_left (prod_exp_sum_bound hq_nonneg ha_nonneg k k) (by positivity)
    calc
      ∑ T ∈ ShortBoardSets k, boardWeight s k b (boardWidth k T) T.card * coefJ k T
          ≤ (k : ℝ) * (((((k - 1) * k ^ k : ℕ) : ℝ) / u) * E) :=
            hStepJ.trans (mul_le_mul_of_nonneg_left hSumCDpos (by positivity))
      _ = ((((k - 1) * k ^ k : ℕ) : ℝ) / u) * ((k : ℝ) * E) := by ring
      _ ≤ ((((k - 1) * k ^ k : ℕ) : ℝ) / u) * 1 :=
            mul_le_mul_of_nonneg_left hkE (by positivity)
      _ = (((k - 1) * k ^ k : ℕ) : ℝ) / ((s - k + 1 : ℕ) : ℝ) := by
            rw [mul_one]
  · -- 3. Type D total charge bound
    let CD_pos := CD.filter (fun p => p.1 + 1 ≤ p.2)
    have hCoefD_le : ∀ T : Finset (BoardVert k),
        coefD k T ≤ ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * (((T.card - boardWidth k T : ℕ)) : ℝ) := by
      intro T
      dsimp [coefD]
      split_ifs
      · positivity
      · exact le_rfl
    have hStepD :
        ∑ T ∈ ShortBoardSets k, boardWeight s k b (boardWidth k T) T.card * coefD k T ≤
          ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) *
            ∑ p ∈ CD_pos,
              (((p.2 - p.1 : ℕ)) : ℝ) *
                ((((ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2)).card : ℝ) *
                  boardWeight s k b p.1 p.2) := by
      calc
        ∑ T ∈ ShortBoardSets k, boardWeight s k b (boardWidth k T) T.card * coefD k T
            ≤ ∑ T ∈ ShortBoardSets k,
                boardWeight s k b (boardWidth k T) T.card *
                  (((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * (((T.card - boardWidth k T : ℕ)) : ℝ)) := by
              refine Finset.sum_le_sum fun T _ =>
                mul_le_mul_of_nonneg_left (hCoefD_le T)
                  (boardWeight_nonneg s k b (boardWidth k T) T.card)
        _ = ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) *
              ∑ p ∈ CD,
                ∑ T ∈ (ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2),
                  boardWeight s k b (boardWidth k T) T.card * (((T.card - boardWidth k T : ℕ)) : ℝ) := by
              rw [hPartitionCD, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun T _ => by ring
        _ = ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) *
              ∑ p ∈ CD_pos,
                (((p.2 - p.1 : ℕ)) : ℝ) *
                  ((((ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2)).card : ℝ) *
                    boardWeight s k b p.1 p.2) := by
              congr 1
              rw [← Finset.sum_filter_add_sum_filter_not CD (fun p => p.1 + 1 ≤ p.2)]
              have hZero : ∑ p ∈ CD.filter (fun p => ¬ p.1 + 1 ≤ p.2),
                  ∑ T ∈ (ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2),
                    boardWeight s k b (boardWidth k T) T.card *
                      (((T.card - boardWidth k T : ℕ)) : ℝ) = 0 := by
                refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun T hT => ?_
                rcases Finset.mem_filter.mp hp with ⟨hpCD, hnot⟩
                have hc_le_d : p.1 ≤ p.2 := (Finset.mem_filter.mp hpCD).2
                rcases Finset.mem_filter.mp hT with ⟨_, hc, hd⟩
                have hpeq : p.2 - p.1 = 0 := by omega
                rw [hc, hd, hpeq, Nat.cast_zero, mul_zero]
              change ∑ p ∈ CD_pos, _ + _ = _
              rw [hZero, add_zero]
              refine Finset.sum_congr rfl fun p _ => ?_
              have hC : ∀ T ∈ (ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2),
                  boardWeight s k b (boardWidth k T) T.card * (((T.card - boardWidth k T : ℕ)) : ℝ) =
                    boardWeight s k b p.1 p.2 * (((p.2 - p.1 : ℕ)) : ℝ) := by
                intro T hT
                rcases Finset.mem_filter.mp hT with ⟨_, hc, hd⟩
                rw [hc, hd]
              rw [Finset.sum_congr rfl hC, Finset.sum_const, nsmul_eq_mul]
              ring
    -- Use h * (a^h / h!) = a * (a^(h-1) / (h-1)!) for p ∈ CD_pos
    have hTermD : ∀ p ∈ CD_pos,
        (((p.2 - p.1 : ℕ)) : ℝ) *
            ((((ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2)).card : ℝ) *
              boardWeight s k b p.1 p.2) ≤
          (((k ^ k : ℕ) : ℝ) * a) *
            ((q ^ (k - p.2) / ((k - p.2).factorial : ℝ)) *
             (a ^ (p.2 - p.1 - 1) / ((p.2 - p.1 - 1).factorial : ℝ))) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpCD, hc1_le_d⟩
      -- Reuse hTermBound logic directly
      rcases Finset.mem_filter.mp hpCD with ⟨hProd, hc_le_d⟩
      rcases Finset.mem_product.mp hProd with ⟨hcIcc, hdIcc⟩
      have hc_pos : 1 ≤ p.1 := (Finset.mem_Icc.mp hcIcc).1
      have hd_lt : p.2 < k := by have := (Finset.mem_Icc.mp hdIcc).2; omega
      have hCardLe :
          (((ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2)).card : ℝ) ≤
            (k.choose p.1 : ℝ) * ((k : ℝ) ^ p.1) * ((k ^ 2).choose (p.2 - p.1) : ℝ) := by
        exact_mod_cast (shortSet_card_bounds (by omega) hc_pos hc_le_d hd_lt).1
      have hWtLe := boardWeight_le_exp_term (b := b) hd_lt hc_le_d hks
      dsimp only at hWtLe
      let j := k - p.2
      let h := p.2 - p.1
      let hm1 := h - 1
      have hh_eq : h = hm1 + 1 := by dsimp [hm1, h]; omega
      have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hh_ne : (h.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)
      have hhm1_ne : (hm1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero hm1)
      have huh_ne : u ^ h ≠ 0 := ne_of_gt (pow_pos hu_pos h)
      have hBase :
          (((ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2)).card : ℝ) *
              boardWeight s k b p.1 p.2 ≤
            ((k ^ k : ℕ) : ℝ) * ((q ^ j / (j.factorial : ℝ)) * (a ^ h / (h.factorial : ℝ))) := by
        calc
          (((ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2)).card : ℝ) *
              boardWeight s k b p.1 p.2
              ≤ ((k.choose p.1 : ℝ) * ((k : ℝ) ^ p.1) * ((k ^ 2).choose h : ℝ)) *
                  (q ^ j * ((k - p.1).factorial : ℝ) / ((j.factorial : ℝ) * u ^ h)) :=
                mul_le_mul hCardLe hWtLe (boardWeight_nonneg s k b p.1 p.2) (by positivity)
          _ = (((k.choose p.1 : ℝ) * ((k - p.1).factorial : ℝ)) * ((k : ℝ) ^ p.1) *
                (((k ^ 2).choose h : ℝ) * (h.factorial : ℝ))) *
                (q ^ j / ((j.factorial : ℝ) * (h.factorial : ℝ) * u ^ h)) := by
                field_simp [hj_ne, hh_ne, huh_ne]
          _ ≤ (((k ^ k : ℕ) : ℝ) * (((k ^ 2 : ℕ) : ℝ) ^ h)) *
                (q ^ j / ((j.factorial : ℝ) * (h.factorial : ℝ) * u ^ h)) :=
                mul_le_mul_of_nonneg_right (hCombProd p.1 h (by omega)) (by positivity)
          _ = ((k ^ k : ℕ) : ℝ) * ((q ^ j / (j.factorial : ℝ)) * (a ^ h / (h.factorial : ℝ))) := by
                change _ = ((k ^ k : ℕ) : ℝ) * ((q ^ j / (j.factorial : ℝ)) * ((((k ^ 2 : ℕ) : ℝ) / u) ^ h / (h.factorial : ℝ)))
                rw [div_pow]
                field_simp [hj_ne, hh_ne, huh_ne]
                rw [div_pow, mul_div_cancel₀ _ huh_ne]
      have hFacCancel : (h : ℝ) * (a ^ h / (h.factorial : ℝ)) = a * (a ^ hm1 / (hm1.factorial : ℝ)) := by
        have hh_fac : (h.factorial : ℝ) = (h : ℝ) * (hm1.factorial : ℝ) := by
          conv_lhs => rw [hh_eq, Nat.factorial_succ, ← hh_eq]
          push_cast; rfl
        have ha_pow : a ^ h = a * a ^ hm1 := by
          conv_lhs => rw [hh_eq, pow_succ']
        have hh_pos_ne : (h : ℝ) ≠ 0 := by
          have : 0 < h := by dsimp [h]; omega
          exact ne_of_gt (Nat.cast_pos.mpr this)
        rw [hh_fac, ha_pow]
        field_simp [hh_pos_ne, hhm1_ne]
      calc
        ((h : ℝ)) *
            ((((ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2)).card : ℝ) *
              boardWeight s k b p.1 p.2)
            ≤ (h : ℝ) *
                (((k ^ k : ℕ) : ℝ) * ((q ^ j / (j.factorial : ℝ)) * (a ^ h / (h.factorial : ℝ)))) :=
              mul_le_mul_of_nonneg_left hBase (by positivity)
        _ = ((k ^ k : ℕ) : ℝ) * (q ^ j / (j.factorial : ℝ)) * ((h : ℝ) * (a ^ h / (h.factorial : ℝ))) := by
              ring
        _ = (((k ^ k : ℕ) : ℝ) * a) *
              ((q ^ j / (j.factorial : ℝ)) * (a ^ hm1 / (hm1.factorial : ℝ))) := by
              rw [hFacCancel]; ring
    let toJHm1 : ℕ × ℕ → ℕ × ℕ := fun p => (k - p.2, p.2 - p.1 - 1)
    have hInjJHm1 : Set.InjOn toJHm1 (CD_pos : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ hEq
      have hc1 : p₁.1 + 1 ≤ p₁.2 := (Finset.mem_filter.mp hp₁).2
      have hd1 : p₁.2 ≤ k - 1 :=
        (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).2).2
      have hc2 : p₂.1 + 1 ≤ p₂.2 := (Finset.mem_filter.mp hp₂).2
      have hd2 : p₂.2 ≤ k - 1 :=
        (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1).2).2
      have hjEq : k - p₁.2 = k - p₂.2 := congrArg Prod.fst hEq
      have hhEq : p₁.2 - p₁.1 - 1 = p₂.2 - p₂.1 - 1 := congrArg Prod.snd hEq
      exact Prod.ext (by omega) (by omega)
    have hMapJHm1 : CD_pos.image toJHm1 ⊆ Finset.Icc 1 k ×ˢ Finset.range k := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpCD, hc1_le_d⟩
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hpCD).1 with ⟨hcIcc, hdIcc⟩
      have hd1 := (Finset.mem_Icc.mp hdIcc).1
      have hd2 := (Finset.mem_Icc.mp hdIcc).2
      have hc1 := (Finset.mem_Icc.mp hcIcc).1
      dsimp only [toJHm1]
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_range.mpr (by omega)⟩
    have hSumD :
        ∑ p ∈ CD_pos,
            (((p.2 - p.1 : ℕ)) : ℝ) *
              ((((ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2)).card : ℝ) *
                boardWeight s k b p.1 p.2) ≤
          (((k ^ k : ℕ) : ℝ) * a) * E := by
      calc
        ∑ p ∈ CD_pos,
            (((p.2 - p.1 : ℕ)) : ℝ) *
              ((((ShortBoardSets k).filter (fun T => boardWidth k T = p.1 ∧ T.card = p.2)).card : ℝ) *
                boardWeight s k b p.1 p.2)
            ≤ ∑ p ∈ CD_pos,
                (((k ^ k : ℕ) : ℝ) * a) *
                  ((q ^ (toJHm1 p).1 / ((toJHm1 p).1.factorial : ℝ)) *
                   (a ^ (toJHm1 p).2 / ((toJHm1 p).2.factorial : ℝ))) :=
              Finset.sum_le_sum hTermD
        _ = (((k ^ k : ℕ) : ℝ) * a) *
              ∑ x ∈ CD_pos.image toJHm1,
                (q ^ x.1 / (x.1.factorial : ℝ)) * (a ^ x.2 / (x.2.factorial : ℝ)) := by
              rw [Finset.sum_image hInjJHm1, Finset.mul_sum]
        _ ≤ (((k ^ k : ℕ) : ℝ) * a) *
              ∑ x ∈ Finset.Icc 1 k ×ˢ Finset.range k,
                (q ^ x.1 / (x.1.factorial : ℝ)) * (a ^ x.2 / (x.2.factorial : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact Finset.sum_le_sum_of_subset_of_nonneg hMapJHm1 fun x _ _ => by positivity
        _ ≤ (((k ^ k : ℕ) : ℝ) * a) * E :=
              mul_le_mul_of_nonneg_left (prod_exp_sum_bound hq_nonneg ha_nonneg k k) (by positivity)
    -- Use 2 * k^2 ≤ (k - 1)^3 for k ≥ 5
    have hK5_ineq : 2 * (k : ℝ) ^ 2 ≤ ((k - 1 : ℕ) : ℝ) ^ 3 := by
      have hNat : 2 * k ^ 2 ≤ (k - 1) ^ 3 := by
        let d := k - 5
        have hk_eq : k = d + 5 := by omega
        have hkm1_eq : k - 1 = d + 4 := by omega
        rw [hkm1_eq, hk_eq]
        have hPoly : (d + 4) ^ 3 = 2 * (d + 5) ^ 2 + (d ^ 3 + 10 * d ^ 2 + 28 * d + 14) := by ring
        omega
      exact_mod_cast hNat
    have hk1_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk1_pos
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    have hCastD : (((k - 1) ^ 2 * k ^ k : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) ^ 2 * ((k ^ k : ℕ) : ℝ) := by
      push_cast; ring
    calc
      ∑ T ∈ ShortBoardSets k, boardWeight s k b (boardWidth k T) T.card * coefD k T
          ≤ ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * ((((k ^ k : ℕ) : ℝ) * a) * E) :=
            hStepD.trans (mul_le_mul_of_nonneg_left hSumD (by positivity))
      _ = (((k ^ k : ℕ) : ℝ) / (2 * u * ((k - 1 : ℕ) : ℝ))) *
            ((2 * (k : ℝ) ^ 2) * ((k : ℝ) * E)) := by
            dsimp [a]
            have hk2_cast : ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
            rw [hk2_cast]
            field_simp [hk1_ne, hu_ne]
      _ ≤ (((k ^ k : ℕ) : ℝ) / (2 * u * ((k - 1 : ℕ) : ℝ))) *
            (((k - 1 : ℕ) : ℝ) ^ 3 * ((k : ℝ) * E)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right hK5_ineq (mul_nonneg (by positivity) hE_nonneg)
      _ = ((((k - 1) ^ 2 * k ^ k : ℕ) : ℝ) / (2 * u)) * ((k : ℝ) * E) := by
            rw [hCastD]
            field_simp [hk1_ne, hu_ne]
      _ ≤ ((((k - 1) ^ 2 * k ^ k : ℕ) : ℝ) / (2 * u)) * 1 :=
            mul_le_mul_of_nonneg_left hkE (by positivity)
      _ = (((k - 1) ^ 2 * k ^ k : ℕ) : ℝ) / (2 * ((s - k + 1 : ℕ) : ℝ)) := by
            rw [mul_one]

/-- **Main Theorem (Exponential Form).**
Let `m = k * (s + 1) - 1`, `b = n - m`, and `u = s - k + 1`.
If `k ≥ 5`, `s ≥ k`, `n ≥ k * (s + 1)` (`b ≥ 1`), and
`k * (Real.exp (b / u) - 1) * Real.exp (k ^ 2 / u) ≤ 1`,
then `erdosMatchingNum k n s = m.choose k`. -/
theorem erdos_matching_near_perfect
    (k s n : ℕ)
    (hk : 5 ≤ k) (hs : k ≤ s) (hn : k * (s + 1) ≤ n)
    (hexp :
      (k : ℝ) *
        (Real.exp (((n - (k * (s + 1) - 1) : ℕ) : ℝ) / ((s - k + 1 : ℕ) : ℝ)) - 1) *
        Real.exp (((k ^ 2 : ℕ) : ℝ) / ((s - k + 1 : ℕ) : ℝ)) ≤ 1) :
    erdosMatchingNum k n s = (k * (s + 1) - 1).choose k := by
  have hb : 1 ≤ n - (k * (s + 1) - 1) := by
    have : 1 ≤ k * (s + 1) := Nat.mul_pos (by omega) (Nat.succ_pos s)
    omega
  exact erdosMatchingNum_eq_of_valid_loads k s n (by omega) hs hn
    (valid_loads_of_exp_bound hk hs hb hexp)

/-- Direct hypergraph upper-bound form of `erdos_matching_near_perfect` for any `k`-uniform
`(s + 1)`-matching-free hypergraph `F` on `Fin n`. -/
theorem erdos_matching_near_perfect_upper_bound
    (k s n : ℕ)
    (hk : 5 ≤ k) (hs : k ≤ s) (hn : k * (s + 1) ≤ n)
    (hexp :
      (k : ℝ) *
        (Real.exp (((n - (k * (s + 1) - 1) : ℕ) : ℝ) / ((s - k + 1 : ℕ) : ℝ)) - 1) *
        Real.exp (((k ^ 2 : ℕ) : ℝ) / ((s - k + 1 : ℕ) : ℝ)) ≤ 1)
    (F : Finset (Finset (Fin n)))
    (hUniform : IsUniform k F) (hFree : IsMatchingFree (s + 1) F) :
    F.card ≤ (k * (s + 1) - 1).choose k := by
  rw [← erdos_matching_near_perfect k s n hk hs hn hexp]
  exact card_le_erdosMatchingNum hUniform hFree

/-- **Explicit Quadratic-Threshold Window Corollary.**
Whenever `k ≥ 5`, `s ≥ 2 * k ^ 2 + k - 1`, `n ≥ k * (s + 1)`, and
`n - (k * (s + 1) - 1) ≤ (s - k + 1) / (2 * k)`, we have
`erdosMatchingNum k n s = (k * (s + 1) - 1).choose k`. -/
theorem erdos_matching_quadratic_window
    (k s n : ℕ)
    (hk : 5 ≤ k)
    (hs : 2 * k ^ 2 + k - 1 ≤ s)
    (hn_low : k * (s + 1) ≤ n)
    (hn_high : n - (k * (s + 1) - 1) ≤ (s - k + 1) / (2 * k)) :
    erdosMatchingNum k n s = (k * (s + 1) - 1).choose k := by
  have hks : k ≤ s := by
    have : 2 * k ≤ 2 * k ^ 2 := by nlinarith
    omega
  refine erdos_matching_near_perfect k s n hk hks hn_low ?_
  let b : ℕ := n - (k * (s + 1) - 1)
  let u : ℕ := s - k + 1
  have hu_ge : 2 * k ^ 2 ≤ u := by dsimp [u]; omega
  have hu_pos_nat : 0 < u := by nlinarith
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu_pos_nat
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h2kb_le_u : 2 * k * b ≤ u := by
    have h1 := Nat.mul_div_le u (2 * k)
    have h2 : 2 * k * b ≤ 2 * k * (u / (2 * k)) := Nat.mul_le_mul_left (2 * k) hn_high
    exact h2.trans h1
  let q : ℝ := (b : ℝ) / (u : ℝ)
  let a : ℝ := ((k ^ 2 : ℕ) : ℝ) / (u : ℝ)
  have hq_nonneg : 0 ≤ q := by dsimp [q]; positivity
  have hkq_le : (k : ℝ) * q ≤ 1 / 2 := by
    dsimp [q]
    rw [← mul_div_assoc, div_le_div_iff₀ hu_pos (by norm_num : (0 : ℝ) < 2)]
    have hReal : (2 * k * b : ℝ) ≤ (u : ℝ) := by exact_mod_cast h2kb_le_u
    linarith
  have hq_le_tenth : q ≤ 1 / 10 := by
    have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : 5 * q ≤ (k : ℝ) * q := mul_le_mul_of_nonneg_right hk5 hq_nonneg
    linarith
  -- 1. Bound k * (exp q - 1) ≤ 5 / 9 via 1 - q ≤ exp (-q)
  have hOneSubQ_pos : 0 < 1 - q := by linarith
  have hExpNeg : 1 - q ≤ Real.exp (-q) := by
    have := Real.add_one_le_exp (-q)
    linarith
  have hExpProd : Real.exp q * Real.exp (-q) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hExpQ_le : Real.exp q ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ hOneSubQ_pos, mul_comm]
    calc
      (1 - q) * Real.exp q ≤ Real.exp (-q) * Real.exp q :=
        mul_le_mul_of_nonneg_right hExpNeg (le_of_lt (Real.exp_pos q))
      _ = 1 := by rw [mul_comm, hExpProd]
  have hKExpSub : (k : ℝ) * (Real.exp q - 1) ≤ 5 / 9 := by
    have hSub : Real.exp q - 1 ≤ q / (1 - q) := by
      have h1 : 1 / (1 - q) - 1 = q / (1 - q) := by
        have hne : 1 - q ≠ 0 := ne_of_gt hOneSubQ_pos
        field_simp [hne]; ring
      linarith
    calc
      (k : ℝ) * (Real.exp q - 1) ≤ (k : ℝ) * (q / (1 - q)) :=
        mul_le_mul_of_nonneg_left hSub (by positivity)
      _ = ((k : ℝ) * q) / (1 - q) := by ring
      _ ≤ (1 / 2) / (9 / 10) := by
        rw [div_le_div_iff₀ hOneSubQ_pos (by norm_num : (0 : ℝ) < 9 / 10)]
        nlinarith
      _ = 5 / 9 := by norm_num
  -- 2. Bound exp a ≤ exp (1 / 2) ≤ 33 / 20
  have ha_le_half : a ≤ 1 / 2 := by
    dsimp [a]
    rw [div_le_div_iff₀ hu_pos (by norm_num : (0 : ℝ) < 2)]
    have hReal : (2 * k ^ 2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge
    have hCast : ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
    rw [hCast]; linarith
  have hExpHalf : Real.exp (1 / 2 : ℝ) ≤ 33 / 20 := by
    have hSq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) < (33 / 20 : ℝ) * (33 / 20 : ℝ) := by
      rw [← Real.exp_add]
      have hHalf : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
      rw [hHalf]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    by_contra! hgt
    have hPos : (0 : ℝ) < 33 / 20 := by norm_num
    nlinarith
  have hExpA_le : Real.exp a ≤ 33 / 20 :=
    (Real.exp_le_exp.mpr ha_le_half).trans hExpHalf
  have hKExpNonneg : 0 ≤ (k : ℝ) * (Real.exp q - 1) := by
    have : 1 ≤ Real.exp q := by have := Real.add_one_le_exp q; linarith
    exact mul_nonneg (by positivity) (by linarith)
  calc
    (k : ℝ) * (Real.exp q - 1) * Real.exp a
        ≤ (5 / 9 : ℝ) * (33 / 20 : ℝ) :=
          mul_le_mul hKExpSub hExpA_le (le_of_lt (Real.exp_pos a)) (by norm_num)
    _ = 11 / 12 := by norm_num
    _ ≤ 1 := by norm_num

end TruthMines.Results.ErdosMatchingNearPerfect
