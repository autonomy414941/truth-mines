module

public import TruthMines.Core.GroupTheory.FiniteAbelianTwoTorsion
public import TruthMines.Results.RyserLatinSquareTransversal.UniversalAbelianQuotient

/-!
# Near `1`-Weights and Odd-Weight Block Characterization for Latin Squares

This module resolves both open questions in §5 of Kyle Pula, *A Generalization of Plexes of Latin
Squares* (`arXiv:1008.0176`, *Discrete Math.* 311 (2011), 577–581).

1. **Question (ii) — Universal Existence of Near `1`-Weights (`every_latin_square_has_near_one_weight`,
   `card_nearOneWeight_missing_symbols_reduced`)**:
   Every Latin square of order `n ≥ 1` admits an integer near `1`-weight for every prescribed
   missing row `i₀` and missing column `j₀` (with exactly `q = n / |H_L| ≥ 1` attainable missing
   symbols `k₀`), alongside integer `2`-weights for all orders and integer `1`-weights for all odd
   orders.
2. **Question (i) — Exact Characterization of Latin Squares Without Odd Integer Weights
   (`no_odd_weight_iff_odd_cyclic_block_pattern`)**:
   For every Latin square `L` of order `n ≥ 1`, the following are equivalent:
   - `¬ HasOddWeight L` (`L` admits no odd integer weight);
   - `¬ HasKWeight L 1` (`L` admits no integer `1`-weight);
   - `L` has an odd-sized cyclic block pattern `HasCyclicBlockPattern L (2 * m) q` (`m ≥ 1`, `Odd q`);
   - `L` has an odd-sized cyclic block pattern `HasCyclicBlockPattern L (2 ^ a) q` where `2 ^ a`
     (`a ≥ 1`) is the largest power of `2` dividing `n` (`n = 2 ^ a * q`, `Odd q`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.RyserLatinSquareTransversal

open scoped BigOperators

open TruthMines.Core.GroupTheory.FiniteAbelianTwoTorsion

/-! ## Group sum, `2`-weights, odd-order `1`-weights, and Pula §5 Question (ii) -/

/-- The sum `D_L = ∑_{i : Fin n} g_i` of all coordinate generators in `UnivGroup L`. -/
def groupSum {n : ℕ} [NeZero n] (L : Fin n → Fin n → Fin n) : UnivGroup L :=
  ∑ i : Fin n, gen L i

theorem groupSum_eq_mult_nsmul_sum_univ {n : ℕ} [NeZero n] {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) [Fintype (UnivGroup L)] :
    groupSum L = mult L • ∑ h : UnivGroup L, h := by
  classical
  unfold groupSum
  have h1 : ∀ i : Fin n, gen L i = ∑ h : UnivGroup L, if gen L i = h then h else 0 := by
    intro i
    simp
  have h1' : (∑ i : Fin n, gen L i) =
      ∑ i : Fin n, ∑ h : UnivGroup L, if gen L i = h then h else 0 :=
    Finset.sum_congr rfl fun i _ => h1 i
  rw [h1', Finset.sum_comm]
  have h2 : ∀ h : UnivGroup L,
      (∑ i : Fin n, if gen L i = h then h else 0) = mult L • h := by
    intro h
    rw [← Finset.sum_filter, Finset.sum_const, ← card_genFiber_eq hL h]
    rfl
  simp_rw [h2]
  refine (Finset.induction_on (Finset.univ : Finset (UnivGroup L)) (by simp) fun a s ha ih => ?_)
  rw [Finset.sum_insert ha, Finset.sum_insert ha, nsmul_add, ih]

theorem two_nsmul_groupSum {n : ℕ} [NeZero n] {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) :
    2 • groupSum L = 0 := by
  have : Fintype (UnivGroup L) := univGroupFintype hL
  rw [groupSum_eq_mult_nsmul_sum_univ hL, ← mul_nsmul, mul_comm, mul_nsmul,
    two_nsmul_sum_univ_eq_zero, smul_zero]

/-- Constant `k`-margin criterion on reduced squares: `HasKWeight L k ↔ k • groupSum L = 0`. -/
theorem hasKWeight_iff_reduced {n : ℕ} [NeZero n] {L : Fin n → Fin n → Fin n}
    (hRed : IsReduced L) (k : ℤ) :
    HasKWeight L k ↔ k • groupSum L = 0 := by
  unfold HasKWeight
  rw [attainableMargins_iff_reduced_proof hRed]
  have hpt : (∑ i : Fin n, (k + k - k) • gen L i) = k • groupSum L := by
    have hk : k + k - k = k := by ring
    simp_rw [hk]
    unfold groupSum
    clear hRed
    refine (Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp) fun a s ha ih => ?_)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, zsmul_add, ih]
  rw [hpt]
  simp

/-- Every Latin square of any order `n` admits an integer `2`-weight (Pula, Theorem 3(1)). -/
theorem every_latin_square_has_two_weight {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) :
    HasKWeight L 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine ⟨0, ?_, ?_, ?_⟩
    · funext i; exact Fin.elim0 i
    · funext j; exact Fin.elim0 j
    · funext k; exact Fin.elim0 k
  · have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hpos⟩
    obtain ⟨ρ, γ, σ, hL', hRed'⟩ := exists_reduced_relabel hL
    rw [← hasKWeight_relabel_iff L ρ γ σ 2, hasKWeight_iff_reduced hRed']
    have h2 := two_nsmul_groupSum hL'
    rwa [two_nsmul, ← two_zsmul] at h2

/-- Every odd-order Latin square admits an integer `1`-weight (Pula, Theorem 3(2)). -/
theorem odd_order_latin_square_has_one_weight {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) (hOdd : Odd n) :
    HasKWeight L 1 := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hOdd.pos⟩
  obtain ⟨ρ, γ, σ, hL', hRed'⟩ := exists_reduced_relabel hL
  rw [← hasKWeight_relabel_iff L ρ γ σ 1, hasKWeight_iff_reduced hRed', one_smul]
  have : Fintype (UnivGroup (relabel L ρ γ σ)) := univGroupFintype hL'
  have hord : n = mult (relabel L ρ γ σ) * Fintype.card (UnivGroup (relabel L ρ γ σ)) := by
    convert order_eq_mult_mul_card_univGroup hL'
  have hOddH : Odd (Fintype.card (UnivGroup (relabel L ρ γ σ))) := by
    rw [hord] at hOdd
    exact (Nat.odd_mul.mp hOdd).2
  have hcard0 : Fintype.card (UnivGroup (relabel L ρ γ σ)) • groupSum (relabel L ρ γ σ) = 0 :=
    card_nsmul_eq_zero_of_addCommGroup _
  exact eq_zero_of_two_pow_nsmul_and_odd_nsmul hOddH 1 (by simpa using two_nsmul_groupSum hL') hcard0

/-- Exact missing-symbol criterion for a near `1`-weight on a reduced Latin square. -/
theorem nearOneWeight_iff_reduced {n : ℕ} [NeZero n] {L : Fin n → Fin n → Fin n}
    (hRed : IsReduced L) (i₀ j₀ k₀ : Fin n) :
    AttainableMargins L (nearOneVec i₀) (nearOneVec j₀) (nearOneVec k₀) ↔
      gen L k₀ = gen L i₀ + gen L j₀ - groupSum L := by
  have hsum_near : ∀ x₀ : Fin n, (∑ x : Fin n, nearOneVec x₀ x) = (n : ℤ) - 1 := by
    intro x₀
    unfold nearOneVec
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
    simp only [ite_true, zero_add]
    have hrest : (∑ x ∈ (Finset.univ : Finset (Fin n)).erase x₀,
        (if x = x₀ then (0 : ℤ) else 1)) =
        ∑ _x ∈ (Finset.univ : Finset (Fin n)).erase x₀, (1 : ℤ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [Finset.ne_of_mem_erase hx]
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x₀),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hnpos : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    omega
  have hgen_near : ∀ x₀ : Fin n, (∑ x : Fin n, nearOneVec x₀ x • gen L x) =
      groupSum L - gen L x₀ := by
    intro x₀
    unfold nearOneVec groupSum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
    simp only [ite_true]
    rw [zero_zsmul, zero_add]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
    have hrest : (∑ x ∈ (Finset.univ : Finset (Fin n)).erase x₀,
        (if x = x₀ then (0 : ℤ) else 1) • gen L x) =
        ∑ x ∈ (Finset.univ : Finset (Fin n)).erase x₀, gen L x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [Finset.ne_of_mem_erase hx]
    rw [hrest]
    abel
  rw [attainableMargins_iff_reduced_proof hRed, hsum_near i₀, hsum_near j₀, hsum_near k₀]
  simp only [true_and]
  have hsplit : (∑ i : Fin n,
      (nearOneVec i₀ i + nearOneVec j₀ i - nearOneVec k₀ i) • gen L i) =
      (∑ i : Fin n, nearOneVec i₀ i • gen L i) +
      (∑ i : Fin n, nearOneVec j₀ i • gen L i) -
      (∑ i : Fin n, nearOneVec k₀ i • gen L i) := by
    have hpt : ∀ i : Fin n,
        (nearOneVec i₀ i + nearOneVec j₀ i - nearOneVec k₀ i) • gen L i =
        nearOneVec i₀ i • gen L i + nearOneVec j₀ i • gen L i - nearOneVec k₀ i • gen L i := by
      intro i
      rw [sub_eq_add_neg (nearOneVec i₀ i + nearOneVec j₀ i), add_zsmul, add_zsmul, neg_zsmul,
        ← sub_eq_add_neg]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsplit, hgen_near i₀, hgen_near j₀, hgen_near k₀]
  constructor
  · intro h
    have : gen L k₀ - (gen L i₀ + gen L j₀ - groupSum L) = 0 := by
      rw [← h]
      abel
    exact sub_eq_zero.mp this
  · intro h
    rw [h]
    abel

/-- On any reduced Latin square `L` of order `n ≥ 1`, for every prescribed missing row `i₀` and
missing column `j₀`, the number of attainable missing symbols `k₀` for a near `1`-weight is
exactly `mult L = n / |UnivGroup L| ≥ 1`. -/
theorem card_nearOneWeight_missing_symbols_reduced_proof {n : ℕ} [NeZero n]
    {L : Fin n → Fin n → Fin n} (hL : IsLatinSquare L) (hRed : IsReduced L)
    (i₀ j₀ : Fin n) :
    by classical exact
      (Finset.univ.filter fun k₀ : Fin n =>
        AttainableMargins L (nearOneVec i₀) (nearOneVec j₀) (nearOneVec k₀)).card = mult L := by
  classical
  have hfilter : (Finset.univ.filter fun k₀ : Fin n =>
      AttainableMargins L (nearOneVec i₀) (nearOneVec j₀) (nearOneVec k₀)) =
      genFiber L (gen L i₀ + gen L j₀ - groupSum L) := by
    ext k₀
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, genFiber,
      nearOneWeight_iff_reduced hRed]
  rw [hfilter]
  exact card_genFiber_eq hL _

/-- **Resolution of Pula §5 Question (ii):** Every Latin square `L` of order `n` admits an integer
near `1`-weight for every prescribed missing row `i₀` and prescribed missing column `j₀`. -/
theorem every_latin_square_has_near_one_weight_proof {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) (i₀ j₀ : Fin n) :
    HasNearOneWeight L i₀ j₀ := by
  classical
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i₀.isLt)⟩
  obtain ⟨ρ, γ, σ, hL', hRed'⟩ := exists_reduced_relabel hL
  have hred_near : HasNearOneWeight (relabel L ρ γ σ) (ρ i₀) (γ j₀) := by
    have hcard := card_nearOneWeight_missing_symbols_reduced_proof hL' hRed' (ρ i₀) (γ j₀)
    have hpos : 0 < (Finset.univ.filter fun k₀ : Fin n =>
        AttainableMargins (relabel L ρ γ σ)
          (nearOneVec (ρ i₀)) (nearOneVec (γ j₀)) (nearOneVec k₀)).card := by
      rw [hcard]
      exact mult_pos _
    obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp hpos
    exact ⟨k₀, (Finset.mem_filter.mp hk₀).2⟩
  rw [hasNearOneWeight_relabel_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hred_near
  exact hred_near

/-! ## Resolution of Pula §5 Question (i): Odd Weights and Even-Cyclic Odd-Block Patterns -/

/-- Build a fiber-preserving equivalence `Fin n ≃ α × Fin q` whenever `f : Fin n → α` has uniform
fiber size `q`. -/
private noncomputable def equivOfUniformFibers {n q : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (f : Fin n → α) (hcard : ∀ a : α, (Finset.univ.filter fun i : Fin n => f i = a).card = q) :
    Fin n ≃ α × Fin q := by
  classical
  let e_fiber : ∀ a : α, {i : Fin n // f i = a} ≃ Fin q := fun a =>
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype]
      exact hcard a)
  exact ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight e_fiber)).trans
    (Equiv.sigmaEquivProd α (Fin q))

/-- Converse obstruction (Pula, Theorem 4): any Latin square having an odd-block pattern of
`(ℤ_{2m}, +)` (`m ≥ 1`, `Odd q`) admits no odd integer weight. -/
theorem not_hasOddWeight_of_even_cyclic_block_pattern {n m q : ℕ}
    {L : Fin n → Fin n → Fin n} (hm : 1 ≤ m) (hOddQ : Odd q)
    (hBlock : HasCyclicBlockPattern L (2 * m) q) :
    ¬ HasOddWeight L := by
  rintro ⟨k, hOddK, w, hr, hc, hs⟩
  obtain ⟨_, _, _, ρ, γ, σ, hadd, _⟩ := hBlock
  have : NeZero (2 * m) := ⟨by omega⟩
  -- Weighted block-label identity in `ZMod (2 * m)`.
  have hzero : (∑ i : Fin n, ∑ j : Fin n,
      (w i j : ZMod (2 * m)) * ((ρ i).1 + (γ j).1 - (σ (L i j)).1)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [hadd i j, sub_self, mul_zero]
  have hsum_equiv : ∀ τ : Fin n ≃ ZMod (2 * m) × Fin q,
      (∑ i : Fin n, (τ i).1) = (q : ZMod (2 * m)) * ∑ x : ZMod (2 * m), x := by
    intro τ
    rw [← Equiv.sum_comp τ.symm (fun i : Fin n => (τ i).1)]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    have hinner : ∀ x : ZMod (2 * m), (∑ _r : Fin q, x) = (q : ZMod (2 * m)) * x := by
      intro x
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hinner]
    rw [← Finset.mul_sum]
  have hrow_sum : (∑ i : Fin n, ∑ j : Fin n, (w i j : ZMod (2 * m)) * (ρ i).1) =
      (k : ZMod (2 * m)) * ((q : ZMod (2 * m)) * ∑ x : ZMod (2 * m), x) := by
    have h1 : ∀ i : Fin n,
        (∑ j : Fin n, (w i j : ZMod (2 * m)) * (ρ i).1) = (k : ZMod (2 * m)) * (ρ i).1 := by
      intro i
      rw [← Finset.sum_mul]
      have hri : (∑ j : Fin n, w i j) = k := congrFun hr i
      have hcast : (∑ j : Fin n, (w i j : ZMod (2 * m))) = (k : ZMod (2 * m)) := by
        rw [← hri]
        push_cast
        rfl
      rw [hcast]
    simp_rw [h1, ← Finset.mul_sum, hsum_equiv ρ]
  have hcol_sum : (∑ i : Fin n, ∑ j : Fin n, (w i j : ZMod (2 * m)) * (γ j).1) =
      (k : ZMod (2 * m)) * ((q : ZMod (2 * m)) * ∑ x : ZMod (2 * m), x) := by
    rw [Finset.sum_comm]
    have h1 : ∀ j : Fin n,
        (∑ i : Fin n, (w i j : ZMod (2 * m)) * (γ j).1) = (k : ZMod (2 * m)) * (γ j).1 := by
      intro j
      rw [← Finset.sum_mul]
      have hcj : (∑ i : Fin n, w i j) = k := congrFun hc j
      have hcast : (∑ i : Fin n, (w i j : ZMod (2 * m))) = (k : ZMod (2 * m)) := by
        rw [← hcj]
        push_cast
        rfl
      rw [hcast]
    simp_rw [h1, ← Finset.mul_sum, hsum_equiv γ]
  have hsym_sum : (∑ i : Fin n, ∑ j : Fin n, (w i j : ZMod (2 * m)) * (σ (L i j)).1) =
      (k : ZMod (2 * m)) * ((q : ZMod (2 * m)) * ∑ x : ZMod (2 * m), x) := by
    have hfib : (∑ s : Fin n, (symMargin L w s : ZMod (2 * m)) * (σ s).1) =
        ∑ i : Fin n, ∑ j : Fin n, (w i j : ZMod (2 * m)) * (σ (L i j)).1 := by
      have hstep : ∀ s : Fin n, (symMargin L w s : ZMod (2 * m)) * (σ s).1 =
          ∑ i : Fin n, ∑ j : Fin n,
            ((if L i j = s then w i j else 0 : ℤ) : ZMod (2 * m)) * (σ s).1 := by
        intro s
        unfold symMargin
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (L i j)]
      · simp
      · intro s _ hs
        have hne : L i j ≠ s := fun h => hs h.symm
        simp [hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ (L i j)))
    rw [← hfib, hs]
    simp_rw [← Finset.mul_sum, hsum_equiv σ]
  have hexpand : (∑ i : Fin n, ∑ j : Fin n,
      (w i j : ZMod (2 * m)) * ((ρ i).1 + (γ j).1 - (σ (L i j)).1)) =
      (k : ZMod (2 * m)) * ((q : ZMod (2 * m)) * ∑ x : ZMod (2 * m), x) := by
    have hpt : ∀ i j : Fin n,
        (w i j : ZMod (2 * m)) * ((ρ i).1 + (γ j).1 - (σ (L i j)).1) =
        (w i j : ZMod (2 * m)) * (ρ i).1 + (w i j : ZMod (2 * m)) * (γ j).1 -
        (w i j : ZMod (2 * m)) * (σ (L i j)).1 := fun i j => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hrow_sum, hcol_sum, hsym_sum]
    ring
  rw [hzero] at hexpand
  -- Compute `∑ x : ZMod (2 * m), x = -(m : ZMod (2 * m))`.
  have hsum_zmod : (∑ x : ZMod (2 * m), x) = -((m : ℕ) : ZMod (2 * m)) := by
    let eFin : Fin (2 * m) ≃ ZMod (2 * m) :=
      { toFun := fun t => (t.val : ZMod (2 * m))
        invFun := fun x => ⟨x.val, ZMod.val_lt x⟩
        left_inv := fun t => by
          ext
          dsimp
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt t.isLt]
        right_inv := fun x => by
          dsimp
          exact ZMod.natCast_zmod_val x }
    rw [← Equiv.sum_comp eFin (fun x : ZMod (2 * m) => x)]
    have hcast : ∀ t : Fin (2 * m), eFin t = (t.val : ZMod (2 * m)) := fun _ => rfl
    simp_rw [hcast]
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => (t : ZMod (2 * m))) (2 * m)]
    rw [← Nat.cast_sum]
    have hnat2 : (∑ t ∈ Finset.range (2 * m), t) * 2 = (m * (2 * m - 1)) * 2 := by
      rw [Finset.sum_range_id_mul_two (2 * m)]
      ring
    have hnat : (∑ t ∈ Finset.range (2 * m), t) = m * (2 * m - 1) :=
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2) hnat2
    rw [hnat, Nat.cast_mul]
    have hsub1 : ((2 * m - 1 : ℕ) : ZMod (2 * m)) = -1 := by
      have h1 : ((2 * m - 1 + 1 : ℕ) : ZMod (2 * m)) = 0 := by
        have : 2 * m - 1 + 1 = 2 * m := by omega
        rw [this, ZMod.natCast_self]
      rw [Nat.cast_add, Nat.cast_one] at h1
      exact eq_neg_of_add_eq_zero_left h1
    rw [hsub1, mul_neg_one]
  rw [hsum_zmod] at hexpand
  have hdvd_zmod : (((k * (q : ℤ) * (m : ℤ) : ℤ)) : ZMod (2 * m)) = 0 := by
    have : -(((k * (q : ℤ) * (m : ℤ) : ℤ)) : ZMod (2 * m)) = 0 := by
      push_cast
      simpa [mul_assoc] using hexpand.symm
    exact neg_eq_zero.mp this
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd_zmod
  have hm_ne : (m : ℤ) ≠ 0 := by omega
  have hdvd2 : (2 : ℤ) ∣ k * (q : ℤ) := by
    have hmul_dvd : (2 : ℤ) * (m : ℤ) ∣ (k * (q : ℤ)) * (m : ℤ) := by
      simpa [Nat.cast_mul, mul_assoc] using hdvd_zmod
    exact (mul_dvd_mul_iff_right hm_ne).mp hmul_dvd
  have hOddQ_int : Odd (q : ℤ) := by
    rcases hOddQ with ⟨r, rfl⟩
    exact ⟨(r : ℤ), by push_cast; ring⟩
  have hOddKQ : Odd (k * (q : ℤ)) := hOddK.mul hOddQ_int
  have hNotDvd : ¬ ((2 : ℤ) ∣ k * (q : ℤ)) := by
    rw [← even_iff_two_dvd, Int.not_even_iff_odd]
    exact hOddKQ
  exact hNotDvd hdvd2

/-- **Forward Characterization (Pula §5 Question (i)):** If a Latin square `L` of order `n ≥ 1` has
no integer `1`-weight, then `n = 2 ^ b * q'` with `b ≥ 1` and `Odd q'`, and `L` has the `q'`-block
pattern of `(ℤ_{2^b}, +)`. -/
theorem exists_two_pow_odd_block_pattern_of_not_hasOneWeight {n : ℕ}
    {L : Fin n → Fin n → Fin n} (hL : IsLatinSquare L) (hNo1 : ¬ HasKWeight L 1) :
    ∃ b q' : ℕ, 1 ≤ b ∧ Odd q' ∧ n = 2 ^ b * q' ∧ HasCyclicBlockPattern L (2 ^ b) q' := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exfalso
    apply hNo1
    refine ⟨0, ?_, ?_, ?_⟩
    · funext i; exact Fin.elim0 i
    · funext j; exact Fin.elim0 j
    · funext k; exact Fin.elim0 k
  · have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hpos⟩
    obtain ⟨ρ₀, γ₀, σ₀, hL', hRed'⟩ := exists_reduced_relabel hL
    let L' := relabel L ρ₀ γ₀ σ₀
    have hNo1' : ¬ HasKWeight L' 1 := fun h => hNo1 ((hasKWeight_relabel_iff L ρ₀ γ₀ σ₀ 1).mp h)
    rw [hasKWeight_iff_reduced hRed', one_smul] at hNo1'
    have : Fintype (UnivGroup L') := univGroupFintype hL'
    have hgrp_ne : groupSum L' ≠ 0 := hNo1'
    have hgrp_eq := groupSum_eq_mult_nsmul_sum_univ hL'
    have hsum_ne : (∑ h : UnivGroup L', h) ≠ 0 := by
      intro hz
      apply hgrp_ne
      rw [hgrp_eq, hz, smul_zero]
    have hOdd_mult : Odd (mult L') := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      rintro ⟨d, hd⟩
      apply hgrp_ne
      rw [hgrp_eq, hd, mul_nsmul, two_nsmul_sum_univ_eq_zero, smul_zero]
    have hT2 : (twoTorsion (UnivGroup L')).card = 2 :=
      sum_univ_ne_zero_iff_card_twoTorsion_eq_two.mp hsum_ne
    obtain ⟨b, M', proj2, hb_pos, hOddM', hcardH, hproj2_fib⟩ :=
      exists_surjective_hom_zmod_two_pow_of_card_twoTorsion_eq_two hT2
    let φ : Fin n → ZMod (2 ^ b) := fun i => proj2 (gen L' i)
    have hφ_add : ∀ i j : Fin n, φ (L' i j) = φ i + φ j := by
      intro i j
      dsimp [φ]
      rw [← gen_add_eq L' i j, map_add]
    let q' : ℕ := mult L' * M'
    have hOdd_q' : Odd q' := hOdd_mult.mul hOddM'
    have hq'_pos : 1 ≤ q' := hOdd_q'.pos
    have hn_eq : n = 2 ^ b * q' := by
      have hord : n = mult L' * Fintype.card (UnivGroup L') := by
        convert order_eq_mult_mul_card_univGroup hL'
      rw [hord, hcardH]
      dsimp [q']
      ring
    have hφ_fib : ∀ t : ZMod (2 ^ b),
        (Finset.univ.filter fun i : Fin n => φ i = t).card = q' := by
      intro t
      have hfilter_eq : ∀ h ∈ Finset.univ.filter (fun h : UnivGroup L' => proj2 h = t),
          ((Finset.univ.filter fun i : Fin n => φ i = t).filter fun i => gen L' i = h) =
          genFiber L' h := by
        intro h hh
        have hph : proj2 h = t := (Finset.mem_filter.mp hh).2
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, genFiber, φ]
        exact ⟨fun ⟨_, hg⟩ => hg, fun hg => ⟨by rw [hg, hph], hg⟩⟩
      have hdecomp' : (Finset.univ.filter fun i : Fin n => φ i = t).card =
          ∑ h ∈ Finset.univ.filter (fun h : UnivGroup L' => proj2 h = t),
            ((Finset.univ.filter fun i : Fin n => φ i = t).filter fun i => gen L' i = h).card := by
        exact Finset.card_eq_sum_card_fiberwise fun i hi => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, φ] at hi ⊢
          exact hi
      rw [hdecomp']
      have hsum_eq :
          (∑ h ∈ Finset.univ.filter (fun h : UnivGroup L' => proj2 h = t),
            ((Finset.univ.filter fun i : Fin n => φ i = t).filter fun i => gen L' i = h).card) =
          ∑ _h ∈ Finset.univ.filter (fun h : UnivGroup L' => proj2 h = t), mult L' := by
        refine Finset.sum_congr rfl fun h hh => ?_
        rw [hfilter_eq h hh, card_genFiber_eq hL' h]
      rw [hsum_eq, Finset.sum_const, hproj2_fib t, smul_eq_mul, mul_comm]
    let eBlock : Fin n ≃ ZMod (2 ^ b) × Fin q' := equivOfUniformFibers φ hφ_fib
    have heBlock_fst : ∀ i : Fin n, (eBlock i).1 = φ i := fun _ => rfl
    have hBlock' : HasCyclicBlockPattern L' (2 ^ b) q' :=
      hasCyclicBlockPattern_of_equivs hL'
        (Nat.one_le_pow b 2 (by omega)) hq'_pos hn_eq eBlock eBlock eBlock
        (fun i j => by rw [heBlock_fst, heBlock_fst, heBlock_fst, hφ_add])
    have hBlockL : HasCyclicBlockPattern L (2 ^ b) q' :=
      (hasCyclicBlockPattern_relabel_iff L ρ₀ γ₀ σ₀).mp hBlock'
    exact ⟨b, q', hb_pos, hOdd_q', hn_eq, hBlockL⟩

/-- **Complete Resolution of Pula §5 Question (i):** For every Latin square `L` of order `n`,
lack of an odd integer weight, lack of an integer `1`-weight, existence of an odd-sized cyclic
block pattern over some even cyclic group `ℤ_{2m}`, and existence of an odd-sized cyclic block
pattern over `ℤ_{2^a}` where `2^a` (`a ≥ 1`) is the largest power of `2` dividing `n`, are all
equivalent. -/
theorem no_odd_weight_iff_odd_cyclic_block_pattern_proof {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) :
    (¬ HasOddWeight L ↔ ¬ HasKWeight L 1) ∧
    (¬ HasOddWeight L ↔ ∃ m q : ℕ, 1 ≤ m ∧ Odd q ∧ HasCyclicBlockPattern L (2 * m) q) ∧
    (¬ HasOddWeight L ↔
      ∃ a q : ℕ, 1 ≤ a ∧ Odd q ∧ n = 2 ^ a * q ∧ HasCyclicBlockPattern L (2 ^ a) q) := by
  have h12 : ¬ HasOddWeight L → ¬ HasKWeight L 1 := fun hno h1 => hno ⟨1, odd_one, h1⟩
  have h24 : ¬ HasKWeight L 1 →
      ∃ a q : ℕ, 1 ≤ a ∧ Odd q ∧ n = 2 ^ a * q ∧ HasCyclicBlockPattern L (2 ^ a) q :=
    exists_two_pow_odd_block_pattern_of_not_hasOneWeight hL
  have h43 : (∃ a q : ℕ, 1 ≤ a ∧ Odd q ∧ n = 2 ^ a * q ∧ HasCyclicBlockPattern L (2 ^ a) q) →
      ∃ m q : ℕ, 1 ≤ m ∧ Odd q ∧ HasCyclicBlockPattern L (2 * m) q := by
    rintro ⟨a, q, ha, hOddQ, _, hBlock⟩
    refine ⟨2 ^ (a - 1), q, Nat.one_le_pow (a - 1) 2 (by omega), hOddQ, ?_⟩
    have hpow : 2 * 2 ^ (a - 1) = 2 ^ a := by
      rw [← pow_succ', show a - 1 + 1 = a by omega]
    rwa [hpow]
  have h31 : (∃ m q : ℕ, 1 ≤ m ∧ Odd q ∧ HasCyclicBlockPattern L (2 * m) q) → ¬ HasOddWeight L := by
    rintro ⟨m, q, hm, hOddQ, hBlock⟩
    exact not_hasOddWeight_of_even_cyclic_block_pattern hm hOddQ hBlock
  exact ⟨⟨h12, fun h2 => h31 (h43 (h24 h2))⟩,
    ⟨fun h1 => h43 (h24 (h12 h1)), h31⟩,
    ⟨fun h1 => h24 (h12 h1), fun h4 => h31 (h43 h4)⟩⟩

end TruthMines.Results.RyserLatinSquareTransversal
