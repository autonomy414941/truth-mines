module

public import TruthMines.CompositionVandermonde.Moments
public import TruthMines.Composition.Histograms
public import TruthMines.EvenSums.Finite
public import TruthMines.OddSums.Packing
public import TruthMines.BinarySidon.Typical

/-!
# Closed-form multi-band Vandermonde rate bounds for even and odd compositional B–MAC codes
-/

@[expose] public section

noncomputable section

namespace TruthMines.CompositionVandermonde

open Finset Function Real Filter
open scoped Classical

open TruthMines.EvenSums TruthMines.OddSums TruthMines.Composition

theorem inverseChance_pos {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    0 < inverseChance q k := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  exact div_pos (pow_pos hq0 _) (ties_pos hq k)

theorem ties_zero (q : ℕ) : (ties q 0).card = 1 := by
  have hbal (v : Tuple 0 (Fin q)) : balanced v := by
    funext c
    simp [half, tally]
  simp [ties, hbal]

theorem inverseChance_zero (q : ℕ) : inverseChance q 0 = 1 := by
  simp [inverseChance, ties_zero]

theorem ties_one (q : ℕ) : (ties q 1).card = q := by
  have hiff (v : Tuple 1 (Fin q)) : balanced v ↔ v (true, 0) = v (false, 0) := by
    constructor
    · intro hb
      have hc := congrFun hb (v (true, 0))
      simp only [half, tally, univ_unique, Fin.default_eq_zero, sum_singleton, ite_true] at hc
      by_contra hne
      simp [Ne.symm hne] at hc
    · intro heq
      funext c
      unfold tally half
      simp only [univ_unique, Fin.default_eq_zero, sum_singleton]
      rw [heq]
  simp_rw [ties, hiff]
  let e : Fin q ↪ Tuple 1 (Fin q) :=
    ⟨fun c _ ↦ c, fun c₁ c₂ h ↦ congrFun h (true, 0)⟩
  have himg : (univ : Finset (Tuple 1 (Fin q))).filter
      (fun v ↦ v (true, 0) = v (false, 0)) = univ.map e := by
    ext v
    simp only [mem_filter, mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hv
      refine ⟨v (true, 0), ?_⟩
      funext ⟨d, j⟩
      fin_cases j
      cases d
      · exact hv
      · rfl
    · rintro ⟨c, rfl⟩
      rfl
  rw [himg, card_map, card_univ, Fintype.card_fin]

theorem inverseChance_one {q : ℕ} (hq : 2 ≤ q) : inverseChance q 1 = q := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold inverseChance
  rw [ties_one]
  ring_nf
  field_simp [hq0]

theorem one_lt_inverseChance {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    1 < inverseChance q k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [inverseChance_one hq]
    exact_mod_cast (show 1 < q by omega)
  · exact prefix_gt hq hk2

private theorem sq_sum_fin_le {q : ℕ} (a : Fin q → ℝ) :
    (∑ i : Fin q, a i) ^ 2 ≤ (q : ℝ) * ∑ i : Fin q, a i ^ 2 := by
  have h0 : (0 : ℝ) ≤ ∑ i : Fin q, ∑ j : Fin q, (a i - a j) ^ 2 :=
    sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ sq_nonneg _))
  have hexp : (∑ i : Fin q, ∑ j : Fin q, (a i - a j) ^ 2) =
      2 * ((q : ℝ) * ∑ i : Fin q, a i ^ 2 - (∑ i : Fin q, a i) ^ 2) := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul]
    rw [← mul_sum]
    ring
  linarith

private def upHist {q : ℕ} (v : Fin q → ℕ) (i j : Fin q) : ℕ :=
  v j + if i = j then 1 else 0

private theorem down_upHist {q : ℕ} (v : Fin q → ℕ) (i : Fin q) :
    down (upHist v i) i = v := by
  funext j
  unfold down upHist
  split <;> omega

private theorem upHist_down {q : ℕ} {u : Fin q → ℕ} {i : Fin q} (hi : 0 < u i) :
    upHist (down u i) i = u := by
  funext j
  unfold upHist down
  split
  · subst j; omega
  · omega

theorem inverseChance_lt_succ {q : ℕ} (hq : 2 ≤ q) (s : ℕ) :
    inverseChance q s < inverseChance q (s + 1) := by
  let c0 : Fin q := ⟨0, by omega⟩
  let c1 : Fin q := ⟨1, by omega⟩
  have hc10 : c1 ≠ c0 := by simp [c0, c1]
  let u0 : Fin q → ℕ := fun c ↦ if c = c0 then s + 1 else 0
  have hu0_mem : u0 ∈ histograms q (s + 1) := by
    rw [mem_histograms]
    simp [u0]
  have hfib_le (u : Fin q → ℕ) :
      ((fiber (s + 1) u).card : ℝ) ^ 2 ≤
        (q : ℝ) * ∑ i : Fin q,
          if 0 < u i then ((fiber s (down u i)).card : ℝ) ^ 2 else 0 := by
    rw [fiber_succ, Nat.cast_sum]
    have hcs := sq_sum_fin_le (fun i : Fin q ↦
      ((if 0 < u i then (fiber s (down u i)).card else 0 : ℕ) : ℝ))
    refine hcs.trans_eq ?_
    congr 1
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp
  have hfib_lt_u0 :
      ((fiber (s + 1) u0).card : ℝ) ^ 2 <
        (q : ℝ) * ∑ i : Fin q,
          if 0 < u0 i then ((fiber s (down u0 i)).card : ℝ) ^ 2 else 0 := by
    have hu0_pos : 0 < u0 c0 := by simp [u0]
    have hu0_other (i : Fin q) (hi : i ≠ c0) : ¬ 0 < u0 i := by simp [u0, hi]
    have hsum1 : (∑ i : Fin q,
        if 0 < u0 i then ((fiber s (down u0 i)).card : ℝ) ^ 2 else 0) =
        ((fiber s (down u0 c0)).card : ℝ) ^ 2 := by
      rw [sum_eq_single c0]
      · simp [hu0_pos]
      · intro i _ hi
        simp [hu0_other i hi]
      · simp
    have hcard_u0 : (fiber (s + 1) u0).card =
        (fiber s (down u0 c0)).card := by
      rw [fiber_succ, sum_eq_single c0]
      · simp [hu0_pos]
      · intro i _ hi
        simp [hu0_other i hi]
      · simp
    have hpos_fib : (0 : ℝ) < ((fiber s (down u0 c0)).card : ℝ) ^ 2 := by
      have hmem : down u0 c0 ∈ histograms q s := by
        rw [mem_histograms]
        exact down_total (mem_histograms.mp hu0_mem) hu0_pos
      have hfp : 0 < (fiber s (down u0 c0)).card := fiber_pos (mem_histograms.mp hmem)
      positivity
    rw [hcard_u0, hsum1]
    have hq_gt : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
    nlinarith
  have hsum_lt :
      (∑ u ∈ histograms q (s + 1), ((fiber (s + 1) u).card : ℝ) ^ 2) <
        ∑ u ∈ histograms q (s + 1),
          (q : ℝ) * ∑ i : Fin q,
            if 0 < u i then ((fiber s (down u i)).card : ℝ) ^ 2 else 0 :=
    sum_lt_sum (fun u _ ↦ hfib_le u) ⟨u0, hu0_mem, hfib_lt_u0⟩
  have hreindex (i : Fin q) :
      (∑ u ∈ histograms q (s + 1),
          if 0 < u i then ((fiber s (down u i)).card : ℝ) ^ 2 else 0) =
        ∑ v ∈ histograms q s, ((fiber s v).card : ℝ) ^ 2 := by
    rw [← sum_filter]
    refine sum_bij (fun u _ ↦ down u i) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [mem_filter, mem_histograms] at hu ⊢
      exact down_total hu.1 hu.2
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [mem_filter] at hu₁ hu₂
      rw [← upHist_down hu₁.2, ← upHist_down hu₂.2, heq]
    · intro v hv
      refine ⟨upHist v i, ?_, down_upHist v i⟩
      simp only [mem_filter, mem_histograms] at hv ⊢
      refine ⟨?_, by simp [upHist]⟩
      unfold upHist
      simp [sum_add_distrib, hv]
    · intros; rfl
  have hrhs :
      (∑ u ∈ histograms q (s + 1),
          (q : ℝ) * ∑ i : Fin q,
            if 0 < u i then ((fiber s (down u i)).card : ℝ) ^ 2 else 0) =
        (q : ℝ) ^ 2 * ((ties q s).card : ℝ) := by
    rw [← mul_sum, sum_comm]
    simp_rw [hreindex, ← collision_sum q s]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [← collision_sum q (s + 1), hrhs] at hsum_lt
  have hts : 0 < ((ties q s).card : ℝ) := ties_pos hq s
  have hts1 : 0 < ((ties q (s + 1)).card : ℝ) := ties_pos hq (s + 1)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  unfold inverseChance
  rw [div_lt_div_iff₀ hts hts1, show 2 * (s + 1) = 2 * s + 2 by omega,
    pow_add (q : ℝ) (2 * s) 2]
  nlinarith [pow_pos hq_pos (2 * s)]

theorem inverseChance_strictMono {q : ℕ} (hq : 2 ≤ q) :
    StrictMono (inverseChance q) :=
  strictMono_nat_of_lt_succ (inverseChance_lt_succ hq)

private def concatTies {q s m : ℕ} (p : Tuple s (Fin q) × Tuple m (Fin q)) :
    Tuple (s + m) (Fin q) :=
  fun ⟨d, k⟩ ↦
    match finSumFinEquiv.symm k with
    | Sum.inl i => p.1 (d, i)
    | Sum.inr j => p.2 (d, j)

private theorem concatTies_injective {q s m : ℕ} :
    Injective (@concatTies q s m) := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  apply Prod.ext
  · funext ⟨d, i⟩
    have hi := congrFun h (d, finSumFinEquiv (Sum.inl i))
    simpa [concatTies] using hi
  · funext ⟨d, j⟩
    have hj := congrFun h (d, finSumFinEquiv (Sum.inr j))
    simpa [concatTies] using hj

private theorem tally_half_concatTies {q s m : ℕ}
    (u : Tuple s (Fin q)) (v : Tuple m (Fin q)) (d : Bool) (c : Fin q) :
    tally (half (concatTies (u, v)) d) c =
      tally (half u d) c + tally (half v d) c := by
  unfold tally half
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  congr 1
  · apply sum_congr rfl; intro i _; simp [concatTies]
  · apply sum_congr rfl; intro j _; simp [concatTies]

/-- Strict submultiplicativity of `inverseChance q` for positive orders. -/
theorem inverseChance_add_lt_mul {q s m : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) (hm : 1 ≤ m) :
    inverseChance q (s + m) < inverseChance q s * inverseChance q m := by
  let c0 : Fin q := ⟨0, by omega⟩
  let c1 : Fin q := ⟨1, by omega⟩
  have hc10 : c1 ≠ c0 := by simp [c0, c1]
  let i0 : Fin s := ⟨0, hs⟩
  let j0 : Fin m := ⟨0, hm⟩
  let k_tr : Fin (s + m) := finSumFinEquiv (Sum.inr j0)
  let k_fa : Fin (s + m) := finSumFinEquiv (Sum.inl i0)
  let w : Tuple (s + m) (Fin q) := fun ⟨d, k⟩ ↦
    if d then (if k = k_tr then c1 else c0) else (if k = k_fa then c1 else c0)
  have hw_tally (d : Bool) (c : Fin q) :
      tally (half w d) c =
        if c = c1 then 1 else if c = c0 then s + m - 1 else 0 := by
    let k_d : Fin (s + m) := if d then k_tr else k_fa
    have hhalf (k : Fin (s + m)) : half w d k = if k = k_d then c1 else c0 := by
      cases d <;> simp [half, w, k_d]
    unfold tally
    simp_rw [hhalf]
    rw [← add_sum_erase _ _ (mem_univ k_d)]
    simp only [ite_true]
    have herase (k : Fin (s + m)) (hk : k ∈ univ.erase k_d) :
        (if (if k = k_d then c1 else c0) = c then 1 else 0) =
          if c0 = c then 1 else 0 := by
      simp [(mem_erase.mp hk).1]
    rw [sum_congr rfl herase, sum_const, card_erase_of_mem (mem_univ k_d),
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases h1 : c = c1
    · subst c; simp [hc10.symm]
    · by_cases h0 : c = c0
      · subst c; simp [hc10]; omega
      · simp [Ne.symm h1, Ne.symm h0, h1, h0]
  have hw_mem : w ∈ ties q (s + m) := by
    rw [ties, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    funext c
    rw [hw_tally true c, hw_tally false c]
  have himg_sub : (ties q s ×ˢ ties q m).image concatTies ⊆ ties q (s + m) := by
    intro z hz
    rcases mem_image.mp hz with ⟨⟨u, v⟩, huv, rfl⟩
    rw [mem_product, ties, ties, mem_filter, mem_filter] at huv
    rw [ties, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    funext c
    rw [tally_half_concatTies, tally_half_concatTies,
      congrFun huv.1.2 c, congrFun huv.2.2 c]
  have hw_not_mem : w ∉ (ties q s ×ˢ ties q m).image concatTies := by
    intro hmem
    rcases mem_image.mp hmem with ⟨⟨u, v⟩, huv, heq⟩
    rw [mem_product, ties, ties, mem_filter, mem_filter] at huv
    have hu_bal := congrFun huv.1.2 c1
    have htrue_zero : tally (half u true) c1 = 0 := by
      unfold tally half
      apply sum_eq_zero
      intro i _
      have hi := congrFun heq (true, finSumFinEquiv (Sum.inl i))
      have hne_k : finSumFinEquiv (Sum.inl i) ≠ k_tr := by
        intro hk
        exact Sum.inl_ne_inr (finSumFinEquiv.injective hk)
      simp only [concatTies, Equiv.symm_apply_apply, w, ite_true, hne_k, ite_false] at hi
      simp [hi, hc10.symm]
    have hfalse_pos : 0 < tally (half u false) c1 := by
      unfold tally half
      refine single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i0) |>.trans_lt' ?_
      have hi := congrFun heq (false, finSumFinEquiv (Sum.inl i0))
      simp only [concatTies, Equiv.symm_apply_apply, w, Bool.false_eq_true, ite_false,
        k_fa, ite_true] at hi
      simp [hi]
    dsimp at hu_bal
    omega
  have hssub : (ties q s ×ˢ ties q m).image concatTies ⊂ ties q (s + m) :=
    ⟨himg_sub, fun h ↦ hw_not_mem (h hw_mem)⟩
  have hcard_lt : (ties q s).card * (ties q m).card < (ties q (s + m)).card := by
    have hc := card_lt_card hssub
    rwa [card_image_of_injective _ concatTies_injective, card_product] at hc
  have hcardR : ((ties q s).card : ℝ) * ((ties q m).card : ℝ) <
      ((ties q (s + m)).card : ℝ) := by exact_mod_cast hcard_lt
  have hts : 0 < ((ties q s).card : ℝ) := ties_pos hq s
  have htm : 0 < ((ties q m).card : ℝ) := ties_pos hq m
  have htsm : 0 < ((ties q (s + m)).card : ℝ) := ties_pos hq (s + m)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  unfold inverseChance
  rw [div_mul_div_comm, div_lt_div_iff₀ htsm (mul_pos hts htm),
    show 2 * (s + m) = 2 * s + 2 * m by omega, pow_add (q : ℝ) (2 * s) (2 * m)]
  exact mul_lt_mul_of_pos_left hcardR (mul_pos (pow_pos hq_pos (2 * s)) (pow_pos hq_pos (2 * m)))

private theorem prod_fin_le_pow {b : ℕ} {M : ℝ} (hM0 : 0 ≤ M) (w : Fin b → ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (hw : ∀ k, w k ≤ M) :
    (∏ k : Fin b, w k) ≤ M ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact mul_le_mul (hw 0) (ih (fun k ↦ w k.succ) (fun k ↦ hw0 k.succ) (fun k ↦ hw k.succ))
      (prod_nonneg (fun k _ ↦ hw0 k.succ)) hM0

private def splitRowsPi (α : Type*) (q b : ℕ) :
    (Fin (b * q) → α) ≃ (Fin b → Fin q → α) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl α)).trans (Equiv.curry (Fin b) (Fin q) α)

theorem CQ_even_upper {q s m a b : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) {A : Type} [Fintype A]
    {f : A → Column q a} {g : A → Column q b} (hc : Blocks s (expand f) (expand g)) :
    CQ q s m f g ≤ 2 * labels s * inverseChance q m ^ b +
      (2 * ((2 * s : ℕ) : ℝ) ^ 2 * Fintype.card A) ^ s := by
  have hsimple : ∑ u ∈ simple s (expand f), cValue q s m g u ≤
      labels s * inverseChance q m ^ b := by
    have hm := multiplicity hs hc
      (fun z : Fin (b * q) → Grid s ↦
        ∏ k : Fin b, qKernel q s m (fun c ↦ (splitRowsPi (Grid s) q b z k c).val))
      (fun _ ↦ prod_nonneg (fun _ _ ↦ qKernel_nonneg q s m _))
    have hsum_e :
        (∑ z : Fin (b * q) → Grid s,
            ∏ k : Fin b, qKernel q s m (fun c ↦ (splitRowsPi (Grid s) q b z k c).val)) ≤
          inverseChance q m ^ b := by
      rw [Equiv.sum_comp (splitRowsPi (Grid s) q b)
          (fun M ↦ ∏ k : Fin b, qKernel q s m (fun c ↦ (M k c).val)),
        ← Fintype.prod_sum (fun (_ : Fin b) (ξ : Fin q → Grid s) ↦
          qKernel q s m (fun c ↦ (ξ c).val)),
        prod_const, card_univ, Fintype.card_fin]
      have h1 : (∑ ξ : Fin q → Grid s, qKernel q s m (fun c ↦ (ξ c).val)) ≤
          inverseChance q m :=
        sum_qKernel_le (α := Fin q → Grid s) hq s m (fun ξ c ↦ (ξ c).val)
          (fun ξ₁ ξ₂ heq ↦ funext (fun c ↦ Fin.ext (congrFun heq c)))
      exact pow_le_pow_left₀ (sum_nonneg (fun _ _ ↦ qKernel_nonneg q s m _)) h1 b
    exact hm.trans (mul_le_mul_of_nonneg_left hsum_e (labels_nonneg s))
  have hbad := CQ_bad (q := q) (s := s) (m := m) hq hs f g (d := 2) (by norm_num)
  have hsplit : ∑ u ∈ simple s (expand f), cValue q s m g u +
      ∑ u ∈ bad s (expand f), cValue q s m g u = CQ q s m f g := by
    unfold simple bad CQ
    exact sum_filter_add_sum_filter_not (hits s (expand f)) Injective (cValue q s m g)
  linarith

private theorem digit_add_bit_eq_delta {s n : ℕ} {A : Type} (j : Slots s)
    (w : A → Word n) (u : Tuple s A) (idx : Fin n) :
    (digit j w u idx).val + bit j.1 (w (u j) idx) = (delta w u idx).val := by
  have hadd : (digit j w u idx).val + bit j.1 (w (u j) idx) =
      ∑ i : Slots s, bit i.1 (w (u i) idx) := by
    unfold digit
    exact sum_erase_add univ (fun i ↦ bit i.1 (w (u i) idx)) (mem_univ j)
  have htrue : (∑ l : Fin s, bit true (w (u (true, l)) idx)) = row w u true idx := by
    unfold row bit
    apply sum_congr rfl
    intro l _
    cases w (u (true, l)) idx <;> rfl
  have hfalse : (∑ l : Fin s, bit false (w (u (false, l)) idx)) + row w u false idx = s := by
    unfold row
    rw [← sum_add_distrib]
    refine (sum_congr rfl (g := fun _ ↦ 1) ?_).trans (by simp)
    intro l _
    unfold bit
    cases w (u (false, l)) idx <;> decide
  have hsum : (∑ i : Slots s, bit i.1 (w (u i) idx)) + row w u false idx =
      row w u true idx + s := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp
    omega
  have hr := row_le w u false idx
  simp only [delta]
  omega

/-- Every `Separates (2 * s - 1) f` code induces `OddSums.Shared s` on any prefix/suffix split. -/
theorem separates_odd_shared {q s a b : ℕ} {A : Type} {f : A → Column q (a + b)}
    (hc : Separates (2 * s - 1) f) :
    Shared s (expand (fun x i ↦ f x (Fin.castAdd b i)))
      (expand (fun x k ↦ f x (Fin.natAdd a k))) := by
  have htests : Tests (2 * s - 1) (expand f) := by
    intro S T hS hT heq
    refine hc S T hS hT ?_
    intro i c
    simpa only [expand_entry] using heq (finProdFinEquiv (i, c))
  intro u v j hu hv hj h1 h2
  apply htests.cancel j hu hv hj
  funext idx
  obtain ⟨⟨i, c⟩, rfl⟩ := finProdFinEquiv.surjective idx
  cases i using Fin.addCases with
  | left i =>
    simpa only [total_entry] using congrFun h1 (finProdFinEquiv (i, c))
  | right k =>
    simpa only [total_entry] using congrFun h2 (finProdFinEquiv (k, c))

theorem CQ_odd_upper {q s m a b : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) {A : Type} [Fintype A]
    {f : A → Column q a} {g : A → Column q b} (hc : Shared s (expand f) (expand g)) :
    CQ q s m f g ≤ 2 * labels s * Fintype.card A * inverseChance q m ^ b +
      (2 * ((2 * s : ℕ) : ℝ) ^ 2 * Fintype.card A) ^ s := by
  let j₀ : Slots s := (true, ⟨0, hs⟩)
  have hval (u : Tuple s A) :
      cValue q s m g u =
        ∏ k : Fin b, qKernel q s m (fun c ↦
          (digit j₀ (expand g) u (finProdFinEquiv (k, c))).val +
            bit j₀.1 (expand g (u j₀) (finProdFinEquiv (k, c)))) := by
    unfold cValue
    apply prod_congr rfl
    intro k _
    congr 1
    funext c
    rw [digit_add_bit_eq_delta]
  have hsimple : ∑ u ∈ simple s (expand f), cValue q s m g u ≤
      labels s * Fintype.card A * inverseChance q m ^ b := by
    simp_rw [hval]
    have hp := packing_for_item j₀ hc
      (fun (x : A) (z : Fin (b * q) → Count s) ↦
        ∏ k : Fin b, qKernel q s m (fun c ↦
          (splitRowsPi (Count s) q b z k c).val +
            bit j₀.1 (expand g x (finProdFinEquiv (k, c)))))
      (fun _ _ ↦ prod_nonneg (fun _ _ ↦ qKernel_nonneg q s m _))
    have hx (x : A) :
        (∑ z : Fin (b * q) → Count s,
            ∏ k : Fin b, qKernel q s m (fun c ↦
              (splitRowsPi (Count s) q b z k c).val +
                bit j₀.1 (expand g x (finProdFinEquiv (k, c))))) ≤
          inverseChance q m ^ b := by
      rw [Equiv.sum_comp (splitRowsPi (Count s) q b)
          (fun M ↦ ∏ k : Fin b, qKernel q s m (fun c ↦
            (M k c).val + bit j₀.1 (expand g x (finProdFinEquiv (k, c))))),
        ← Fintype.prod_sum (fun (k : Fin b) (ξ : Fin q → Count s) ↦
          qKernel q s m (fun c ↦ (ξ c).val + bit j₀.1 (expand g x (finProdFinEquiv (k, c)))))]
      have h1 (k : Fin b) :
          (∑ ξ : Fin q → Count s,
              qKernel q s m (fun c ↦
                (ξ c).val + bit j₀.1 (expand g x (finProdFinEquiv (k, c))))) ≤
            inverseChance q m :=
        sum_qKernel_le (α := Fin q → Count s) hq s m
          (fun ξ c ↦ (ξ c).val + bit j₀.1 (expand g x (finProdFinEquiv (k, c))))
          (fun ξ₁ ξ₂ heq ↦ funext (fun c ↦ Fin.ext (Nat.add_right_cancel (congrFun heq c))))
      exact prod_fin_le_pow (inverseChance_pos hq m).le _
        (fun _ ↦ sum_nonneg (fun _ _ ↦ qKernel_nonneg q s m _)) h1
    refine hp.trans ?_
    have hsumx : (∑ x : A, ∑ z : Fin (b * q) → Count s,
        ∏ k : Fin b, qKernel q s m (fun c ↦
          (splitRowsPi (Count s) q b z k c).val +
            bit j₀.1 (expand g x (finProdFinEquiv (k, c))))) ≤
        (Fintype.card A : ℝ) * inverseChance q m ^ b :=
      (sum_le_sum (fun x _ ↦ hx x)).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_left hsumx (labels_nonneg s)).trans_eq (by ring)
  have hbad := CQ_bad (q := q) (s := s) (m := m) hq hs f g (d := 2) (by norm_num)
  have hsplit : ∑ u ∈ simple s (expand f), cValue q s m g u +
      ∑ u ∈ bad s (expand f), cValue q s m g u = CQ q s m f g := by
    unfold simple bad CQ
    exact sum_filter_add_sum_filter_not (hits s (expand f)) Injective (cValue q s m g)
  linarith

/-- Unified prefix-suffix length split for `inverseChance q` and order parameter `t > s`. -/
private theorem comp_vandermonde_split {q s m t : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s)
    (hm : 1 ≤ m) (hst : s < t) (n : ℕ) :
    let P := log (inverseChance q s)
    let Pb := log (inverseChance q (s + m)) - log (inverseChance q m)
    let Sb := log (inverseChance q m)
    let D := ((t : ℝ) - s) * (P - Pb) + (s : ℝ) * Sb
    let R := max (P * Sb / D) (Pb / (s : ℝ))
    ∃ a b : ℕ, n = a + b ∧
      inverseChance q s ^ a * inverseChance q (s + m) ^ b ≤
        inverseChance q (s + m) * exp ((t : ℝ) * ((n : ℝ) * R)) ∧
      inverseChance q s ^ a * (inverseChance q (s + m) / inverseChance q m) ^ b ≤
        (inverseChance q (s + m) / inverseChance q m) * exp ((s : ℝ) * ((n : ℝ) * R)) := by
  intro P Pb Sb D R
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hts : (0 : ℝ) < (t : ℝ) - s := by
    have : (s : ℝ) < t := by exact_mod_cast hst
    linarith
  have hP : 0 < P := log_pos (one_lt_inverseChance hq hs)
  have hSb : 0 < Sb := log_pos (one_lt_inverseChance hq hm)
  have hbm_lt : inverseChance q m < inverseChance q (s + m) :=
    inverseChance_strictMono hq (by omega)
  have hPb : 0 < Pb := by
    dsimp [Pb]
    linarith [log_lt_log (inverseChance_pos hq m) hbm_lt]
  have hP_gt_Pb : Pb < P := by
    dsimp [P, Pb]
    have hlt := log_lt_log (inverseChance_pos hq (s + m)) (inverseChance_add_lt_mul hq hs hm)
    rw [log_mul (inverseChance_pos hq s).ne' (inverseChance_pos hq m).ne'] at hlt
    linarith
  have hD : 0 < D := by
    dsimp [D]
    have : 0 < P - Pb := sub_pos.mpr hP_gt_Pb
    positivity
  have hR1 : P * Sb / D ≤ R := le_max_left _ _
  have hR2 : Pb / (s : ℝ) ≤ R := le_max_right _ _
  suffices hEx : ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      p * P + (1 - p) * (Pb + Sb) ≤ (t : ℝ) * R ∧
      p * P + (1 - p) * Pb ≤ (s : ℝ) * R by
    rcases hEx with ⟨p, hp0, hp1, hc1, hc2⟩
    let a : ℕ := ⌊(n : ℝ) * p⌋₊
    have ha_le : (a : ℝ) ≤ (n : ℝ) * p := Nat.floor_le (by positivity)
    have han : a ≤ n := by
      exact_mod_cast ha_le.trans (mul_le_of_le_one_right (Nat.cast_nonneg n) hp1)
    let b : ℕ := n - a
    have hnab : n = a + b := (Nat.add_sub_of_le han).symm
    have hb_le : (b : ℝ) ≤ (n : ℝ) * (1 - p) + 1 := by
      have hnR : (n : ℝ) = a + b := by exact_mod_cast hnab
      linarith [show (n : ℝ) * p < (a : ℝ) + 1 from Nat.lt_floor_add_one _]
    refine ⟨a, b, hnab, ?_, ?_⟩
    · apply (log_le_log_iff
        (mul_pos (pow_pos (inverseChance_pos hq s) a) (pow_pos (inverseChance_pos hq (s + m)) b))
        (mul_pos (inverseChance_pos hq (s + m)) (exp_pos _))).mp
      rw [log_mul (pow_pos (inverseChance_pos hq s) a).ne'
          (pow_pos (inverseChance_pos hq (s + m)) b).ne',
        log_mul (inverseChance_pos hq (s + m)).ne' (exp_pos _).ne', log_pow, log_pow, log_exp]
      have hlog_sm : log (inverseChance q (s + m)) = Pb + Sb := by dsimp [Pb, Sb]; ring
      rw [hlog_sm]
      have h1 : (a : ℝ) * P ≤ (n : ℝ) * p * P := mul_le_mul_of_nonneg_right ha_le hP.le
      have h2 : (b : ℝ) * (Pb + Sb) ≤ ((n : ℝ) * (1 - p) + 1) * (Pb + Sb) :=
        mul_le_mul_of_nonneg_right hb_le (by positivity)
      have h3 := mul_le_mul_of_nonneg_left hc1 (Nat.cast_nonneg (α := ℝ) n)
      dsimp [P] at h1
      linarith
    · have hrat_pos : 0 < inverseChance q (s + m) / inverseChance q m :=
        div_pos (inverseChance_pos hq (s + m)) (inverseChance_pos hq m)
      apply (log_le_log_iff
        (mul_pos (pow_pos (inverseChance_pos hq s) a) (pow_pos hrat_pos b))
        (mul_pos hrat_pos (exp_pos _))).mp
      rw [log_mul (pow_pos (inverseChance_pos hq s) a).ne' (pow_pos hrat_pos b).ne',
        log_mul hrat_pos.ne' (exp_pos _).ne', log_pow, log_pow, log_exp,
        log_div (inverseChance_pos hq (s + m)).ne' (inverseChance_pos hq m).ne']
      have h1 : (a : ℝ) * P ≤ (n : ℝ) * p * P := mul_le_mul_of_nonneg_right ha_le hP.le
      have h2 : (b : ℝ) * Pb ≤ ((n : ℝ) * (1 - p) + 1) * Pb :=
        mul_le_mul_of_nonneg_right hb_le hPb.le
      have h3 := mul_le_mul_of_nonneg_left hc2 (Nat.cast_nonneg (α := ℝ) n)
      dsimp [P, Pb] at h1 h2 ⊢
      linarith
  by_cases hfeas : ((t : ℝ) - s) * Pb ≤ (s : ℝ) * Sb
  · let p : ℝ := ((s : ℝ) * Sb - ((t : ℝ) - s) * Pb) / D
    have hp0 : 0 ≤ p := div_nonneg (sub_nonneg.mpr hfeas) hD.le
    have hp1 : p ≤ 1 := by
      rw [div_le_one hD]
      dsimp [D]
      linarith [mul_pos hts hP]
    refine ⟨p, hp0, hp1, ?_, ?_⟩
    · have hid : p * P + (1 - p) * (Pb + Sb) = (t : ℝ) * (P * Sb / D) := by
        dsimp [p, D]
        field_simp [hD.ne']
        ring
      rw [hid]
      exact mul_le_mul_of_nonneg_left hR1 (by positivity)
    · have hid : p * P + (1 - p) * Pb = (s : ℝ) * (P * Sb / D) := by
        dsimp [p, D]
        field_simp [hD.ne']
        ring
      rw [hid]
      exact mul_le_mul_of_nonneg_left hR1 hs0.le
  · push Not at hfeas
    refine ⟨0, le_refl 0, zero_le_one, ?_, ?_⟩
    · simp only [zero_mul, sub_zero, one_mul, zero_add]
      have hlt : Pb + Sb ≤ (t : ℝ) * (Pb / (s : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hs0]
        linarith
      exact hlt.trans (mul_le_mul_of_nonneg_left hR2 (by positivity))
    · simp only [zero_mul, sub_zero, one_mul, zero_add]
      have hid : Pb = (s : ℝ) * (Pb / (s : ℝ)) := by field_simp [hs0.ne']
      rw [hid]
      exact mul_le_mul_of_nonneg_left hR2 hs0.le

/-- Closed-form multi-band Vandermonde upper rate in nats for even orders `h = 2s`. -/
def compEvenBound (q s m : ℕ) : ℝ :=
  max (log (inverseChance q s) * log (inverseChance q m) /
        ((s : ℝ) *
          (log (inverseChance q s) + 2 * log (inverseChance q m) -
            log (inverseChance q (s + m)))))
    ((log (inverseChance q (s + m)) - log (inverseChance q m)) / (s : ℝ))

/-- Closed-form multi-band Vandermonde upper rate in nats for odd orders `h = 2s - 1`. -/
def compOddBound (q s m : ℕ) : ℝ :=
  max (log (inverseChance q s) * log (inverseChance q m) /
        (((s : ℝ) - 1) * log (inverseChance q s) +
          (2 * (s : ℝ) - 1) * log (inverseChance q m) -
          ((s : ℝ) - 1) * log (inverseChance q (s + m))))
    ((log (inverseChance q (s + m)) - log (inverseChance q m)) / (s : ℝ))

/-- Multi-band Vandermonde rate upper bound for even-order `q`-ary B–MAC codes (`2s ≥ 4`). -/
theorem even_compositional_vandermonde_rate {q s m : ℕ} {r : ℝ}
    (hq : 2 ≤ q) (hs : 2 ≤ s) (hm : 1 ≤ m) (hr : compEvenBound q s m < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Column q n),
      Separates (2 * s) f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * r) := by
  let R := compEvenBound q s m
  let K : ℝ := 2 * labels s * inverseChance q (s + m) +
    (inverseChance q (s + m) / inverseChance q m) * ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hK : 0 < K := by
    have := labels_nonneg s
    have := inverseChance_pos hq (s + m)
    have := inverseChance_pos hq m
    dsimp [K]
    positivity
  apply eventually_atTop.1
  filter_upwards [BinarySidon.exponential_decay 0 (mul_pos hs0 (sub_pos.mpr hr))
    (inv_pos.mpr hK)] with n hn
  intro A _ f hf
  by_cases hsmall : (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * R)
  · exact hsmall.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.le (Nat.cast_nonneg n)))
  have hMgt : exp ((n : ℝ) * R) < Fintype.card A := lt_of_not_ge hsmall
  have hMpos : (0 : ℝ) < Fintype.card A := (exp_pos _).trans hMgt
  simp only [pow_zero, one_mul] at hn
  rw [neg_mul, exp_neg] at hn
  have hK_le0 : K ≤ exp ((n : ℝ) * ((s : ℝ) * (r - R))) :=
    (inv_le_inv₀ (exp_pos _) hK).mp hn
  obtain ⟨a, b, hnab, hsplit1, hsplit2⟩ :=
    comp_vandermonde_split (q := q) (s := s) (m := m) (t := 2 * s) hq (by omega) hm (by omega) n
  have hR_eq : max (log (inverseChance q s) * log (inverseChance q m) /
        ((((2 * s : ℕ) : ℝ) - s) *
          (log (inverseChance q s) -
            (log (inverseChance q (s + m)) - log (inverseChance q m))) +
          (s : ℝ) * log (inverseChance q m)))
      ((log (inverseChance q (s + m)) - log (inverseChance q m)) / (s : ℝ)) = R := by
    dsimp [R, compEvenBound]
    congr 2
    push_cast
    ring
  rw [hR_eq] at hsplit1 hsplit2
  subst n
  let fp (x : A) (i : Fin a) : Fin q := f x (Fin.castAdd b i)
  let gp (x : A) (k : Fin b) : Fin q := f x (Fin.natAdd a k)
  have hblk : Blocks s (expand fp) (expand gp) := blocks hf
  have hlow := CQ_lower hq s m fp gp
  have hup := CQ_even_upper (m := m) hq (by omega : 1 ≤ s) hblk
  have hcomb := hlow.trans (mul_le_mul_of_nonneg_left hup
    (mul_nonneg (pow_nonneg (inverseChance_pos hq s).le a)
      (pow_nonneg (inverseChance_pos hq (s + m)).le b)))
  have hdiv : (Fintype.card A : ℝ) ^ (2 * s) ≤
      2 * labels s * (inverseChance q s ^ a * inverseChance q (s + m) ^ b) +
        (inverseChance q s ^ a * (inverseChance q (s + m) / inverseChance q m) ^ b) *
          ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) * (Fintype.card A : ℝ) ^ s := by
    have hbm_pos : 0 < inverseChance q m ^ b := pow_pos (inverseChance_pos hq m) b
    apply le_of_mul_le_mul_right _ hbm_pos
    refine hcomb.trans_eq ?_
    rw [div_pow, mul_pow (2 * ((2 * s : ℕ) : ℝ) ^ 2) (Fintype.card A : ℝ) s]
    have hne : inverseChance q m ^ b ≠ 0 := hbm_pos.ne'
    field_simp [hne]
  have hexp2s : exp (((2 * s : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) ≤
      exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
    have hMs : exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) ≤ (Fintype.card A : ℝ) ^ s := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le hMgt.le s
    have h2 : exp (((2 * s : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) =
        exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) *
          exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) := by
      rw [← exp_add]
      push_cast
      ring_nf
    rw [h2]
    exact mul_le_mul_of_nonneg_left hMs (exp_pos _).le
  have hMs_bound : (Fintype.card A : ℝ) ^ s ≤
      K * exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) := by
    apply le_of_mul_le_mul_right _ (pow_pos hMpos s)
    rw [← pow_add, ← two_mul]
    refine hdiv.trans ?_
    have ht1 : 2 * labels s * (inverseChance q s ^ a * inverseChance q (s + m) ^ b) ≤
        2 * labels s * inverseChance q (s + m) *
          exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
      have := labels_nonneg s
      have := inverseChance_pos hq (s + m)
      calc
        2 * labels s * (inverseChance q s ^ a * inverseChance q (s + m) ^ b)
          ≤ 2 * labels s * (inverseChance q (s + m) *
              exp (((2 * s : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R))) :=
            mul_le_mul_of_nonneg_left hsplit1 (by positivity)
        _ = 2 * labels s * inverseChance q (s + m) *
              exp (((2 * s : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) := by ring
        _ ≤ 2 * labels s * inverseChance q (s + m) *
              (exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left hexp2s (by positivity)
        _ = _ := by ring
    have ht2 : (inverseChance q s ^ a * (inverseChance q (s + m) / inverseChance q m) ^ b) *
          ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) * (Fintype.card A : ℝ) ^ s ≤
        (inverseChance q (s + m) / inverseChance q m) * ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) *
          exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsplit2 (by positivity))
        (pow_nonneg hMpos.le s)).trans_eq ?_
      ring
    refine (add_le_add ht1 ht2).trans_eq ?_
    dsimp [K]
    ring
  apply le_of_pow_le_pow_left₀ (show s ≠ 0 by omega) (by positivity)
  refine (hMs_bound.trans (mul_le_mul_of_nonneg_right hK_le0 (exp_pos _).le)).trans_eq ?_
  rw [← exp_add, ← exp_nat_mul]
  congr 1
  ring

/-- Multi-band Vandermonde rate upper bound for odd-order `q`-ary B–MAC codes (`2s - 1 ≥ 3`). -/
theorem odd_compositional_vandermonde_rate {q s m : ℕ} {r : ℝ}
    (hq : 2 ≤ q) (hs : 2 ≤ s) (hm : 1 ≤ m) (hr : compOddBound q s m < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Column q n),
      Separates (2 * s - 1) f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * r) := by
  let R := compOddBound q s m
  let K : ℝ := 2 * labels s * inverseChance q (s + m) +
    (inverseChance q (s + m) / inverseChance q m) * ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hK : 0 < K := by
    have := labels_nonneg s
    have := inverseChance_pos hq (s + m)
    have := inverseChance_pos hq m
    dsimp [K]
    positivity
  apply eventually_atTop.1
  filter_upwards [BinarySidon.exponential_decay 0 (mul_pos hs0 (sub_pos.mpr hr))
    (inv_pos.mpr hK)] with n hn
  intro A _ f hf
  by_cases hsmall : (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * R)
  · exact hsmall.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.le (Nat.cast_nonneg n)))
  have hMgt : exp ((n : ℝ) * R) < Fintype.card A := lt_of_not_ge hsmall
  have hMpos : (0 : ℝ) < Fintype.card A := (exp_pos _).trans hMgt
  simp only [pow_zero, one_mul] at hn
  rw [neg_mul, exp_neg] at hn
  have hK_le0 : K ≤ exp ((n : ℝ) * ((s : ℝ) * (r - R))) :=
    (inv_le_inv₀ (exp_pos _) hK).mp hn
  obtain ⟨a, b, hnab, hsplit1, hsplit2⟩ :=
    comp_vandermonde_split (q := q) (s := s) (m := m) (t := 2 * s - 1) hq
      (by omega) hm (by omega) n
  have hR_eq : max (log (inverseChance q s) * log (inverseChance q m) /
        ((((2 * s - 1 : ℕ) : ℝ) - s) *
          (log (inverseChance q s) -
            (log (inverseChance q (s + m)) - log (inverseChance q m))) +
          (s : ℝ) * log (inverseChance q m)))
      ((log (inverseChance q (s + m)) - log (inverseChance q m)) / (s : ℝ)) = R := by
    dsimp [R, compOddBound]
    congr 2
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * s)]
    push_cast
    ring
  rw [hR_eq] at hsplit1 hsplit2
  subst n
  let fp (x : A) (i : Fin a) : Fin q := f x (Fin.castAdd b i)
  let gp (x : A) (k : Fin b) : Fin q := f x (Fin.natAdd a k)
  have hsh : Shared s (expand fp) (expand gp) := separates_odd_shared hf
  have hlow := CQ_lower hq s m fp gp
  have hup := CQ_odd_upper (m := m) hq (by omega : 1 ≤ s) hsh
  have hcomb := hlow.trans (mul_le_mul_of_nonneg_left hup
    (mul_nonneg (pow_nonneg (inverseChance_pos hq s).le a)
      (pow_nonneg (inverseChance_pos hq (s + m)).le b)))
  have hdiv : (Fintype.card A : ℝ) ^ (2 * s) ≤
      2 * labels s * (Fintype.card A : ℝ) *
          (inverseChance q s ^ a * inverseChance q (s + m) ^ b) +
        (inverseChance q s ^ a * (inverseChance q (s + m) / inverseChance q m) ^ b) *
          ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) * (Fintype.card A : ℝ) ^ s := by
    have hbm_pos : 0 < inverseChance q m ^ b := pow_pos (inverseChance_pos hq m) b
    apply le_of_mul_le_mul_right _ hbm_pos
    refine hcomb.trans_eq ?_
    rw [div_pow, mul_pow (2 * ((2 * s : ℕ) : ℝ) ^ 2) (Fintype.card A : ℝ) s]
    have hne : inverseChance q m ^ b ≠ 0 := hbm_pos.ne'
    field_simp [hne]
  have hexp_odd : (Fintype.card A : ℝ) *
      exp (((2 * s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) ≤
      exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
    have hMs1 : exp (((s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) ≤
        (Fintype.card A : ℝ) ^ (s - 1) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le hMgt.le (s - 1)
    have h2 : exp (((2 * s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) =
        exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) *
          exp (((s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) := by
      rw [← exp_add, Nat.cast_sub (by omega : 1 ≤ 2 * s), Nat.cast_sub (by omega : 1 ≤ s)]
      push_cast
      ring_nf
    rw [h2]
    calc
      (Fintype.card A : ℝ) * (exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) *
          exp (((s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)))
        ≤ (Fintype.card A : ℝ) * (exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) *
            (Fintype.card A : ℝ) ^ (s - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hMs1 (exp_pos _).le) hMpos.le
      _ = exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) *
            ((Fintype.card A : ℝ) * (Fintype.card A : ℝ) ^ (s - 1)) := by ring
      _ = exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ s)]
  have hMs_bound : (Fintype.card A : ℝ) ^ s ≤
      K * exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) := by
    apply le_of_mul_le_mul_right _ (pow_pos hMpos s)
    rw [← pow_add, ← two_mul]
    refine hdiv.trans ?_
    have ht1 : 2 * labels s * (Fintype.card A : ℝ) *
          (inverseChance q s ^ a * inverseChance q (s + m) ^ b) ≤
        2 * labels s * inverseChance q (s + m) *
          exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
      have := labels_nonneg s
      have := inverseChance_pos hq (s + m)
      calc
        2 * labels s * (Fintype.card A : ℝ) *
            (inverseChance q s ^ a * inverseChance q (s + m) ^ b)
          ≤ 2 * labels s * (Fintype.card A : ℝ) *
              (inverseChance q (s + m) *
                exp (((2 * s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R))) :=
            mul_le_mul_of_nonneg_left hsplit1 (by positivity)
        _ = 2 * labels s * inverseChance q (s + m) *
              ((Fintype.card A : ℝ) *
                exp (((2 * s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R))) := by ring
        _ ≤ 2 * labels s * inverseChance q (s + m) *
              (exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left hexp_odd (by positivity)
        _ = _ := by ring
    have ht2 : (inverseChance q s ^ a * (inverseChance q (s + m) / inverseChance q m) ^ b) *
          ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) * (Fintype.card A : ℝ) ^ s ≤
        (inverseChance q (s + m) / inverseChance q m) * ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) *
          exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsplit2 (by positivity))
        (pow_nonneg hMpos.le s)).trans_eq ?_
      ring
    refine (add_le_add ht1 ht2).trans_eq ?_
    dsimp [K]
    ring
  apply le_of_pow_le_pow_left₀ (show s ≠ 0 by omega) (by positivity)
  refine (hMs_bound.trans (mul_le_mul_of_nonneg_right hK_le0 (exp_pos _).le)).trans_eq ?_
  rw [← exp_add, ← exp_nat_mul]
  congr 1
  ring

end TruthMines.CompositionVandermonde
