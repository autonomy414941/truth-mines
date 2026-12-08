module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Phase-Type and Acyclic Phase-Type Representations

Continuous-time Markov chain (CTMC) phase-type representations `(α, T)` on `Fin n`, discrete
maximum principle and nonsingularity of `-T`, equivalence between absence of directed cycles and
upper-triangular state ordering, raw absorption-time moments `m_k = k! αᵀ (-T)⁻ᵏ 1`, and minimal
PH / APH order predicates under both initial-atom conventions.
-/

@[expose] public section

namespace TruthMines.CyclicPhaseMomentMatching

open scoped BigOperators
open Matrix Equiv

/-- All-ones column vector on `Fin n`. -/
def onesVec (n : ℕ) : Fin n → ℝ := fun _ => 1

/-- Exit rate vector `(-T) *ᵥ 1` to the absorbing state. -/
def exitRateVec {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  fun i => -∑ j : Fin n, T i j

/-- A transient continuous-time Markov chain sub-generator on `Fin n`: negative diagonal rates,
nonnegative off-diagonal jump rates, nonpositive row sums, and no nonempty closed subset without
positive exit or escape (equivalently, every transient state reaches absorption). -/
structure IsSubgenerator {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Prop where
  diag_neg : ∀ i : Fin n, T i i < 0
  offDiag_nonneg : ∀ i j : Fin n, i ≠ j → 0 ≤ T i j
  rowSum_nonpos : ∀ i : Fin n, ∑ j : Fin n, T i j ≤ 0
  noClosedSubset :
    ∀ C : Finset (Fin n), C.Nonempty →
      ∃ i ∈ C, (∑ j : Fin n, T i j < 0) ∨ (∃ j ∉ C, 0 < T i j)

/-- Discrete maximum principle for a CTMC sub-generator: `(-T) x ≥ 0` implies `x ≥ 0`. -/
theorem IsSubgenerator.nonneg_of_neg_mulVec_nonneg {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsSubgenerator T)
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, 0 ≤ ((-T) *ᵥ x) i) :
    ∀ i : Fin n, 0 ≤ x i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro i; exact Fin.elim0 i
  · have h_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image Finset.univ x h_univ
    let m : ℝ := x i_min
    suffices hm : 0 ≤ m by
      intro i
      exact le_trans hm (hi_min i (Finset.mem_univ i))
    by_contra hm_neg
    push Not at hm_neg
    let C : Finset (Fin n) := Finset.univ.filter (fun i => x i ≤ m)
    have hC_ne : C.Nonempty := ⟨i_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    have hC_eq : ∀ i ∈ C, x i = m := by
      intro i hi
      exact le_antisymm (Finset.mem_filter.mp hi).2 (hi_min i (Finset.mem_univ i))
    have hC_gt : ∀ j ∉ C, m < x j := by
      intro j hj
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
      exact hj
    obtain ⟨i, hiC, h_esc⟩ := hT.noClosedSubset C hC_ne
    have hxi : x i = m := hC_eq i hiC
    have hrow_decomp : ((-T) *ᵥ x) i =
        (-∑ j : Fin n, T i j) * m + ∑ j : Fin n, (if j = i then 0 else T i j * (m - x j)) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply]
      have h1 : (-∑ j : Fin n, T i j) * m = ∑ j : Fin n, (-T i j * m) := by
        rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      rw [h1, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j = i
      · subst hji; simp [hxi]
      · simp [hji]; ring
    have h_sum_nonpos : ∑ j : Fin n, (if j = i then 0 else T i j * (m - x j)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro j _
      by_cases hji : j = i
      · simp [hji]
      · simp only [hji, ite_false]
        have h1 : 0 ≤ T i j := hT.offDiag_nonneg i j (Ne.symm hji)
        have h2 : m - x j ≤ 0 := sub_nonpos.mpr (hi_min j (Finset.mem_univ j))
        exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    have h_exit_nonpos : (-∑ j : Fin n, T i j) * m ≤ 0 := by
      have he : 0 ≤ -∑ j : Fin n, T i j := neg_nonneg.mpr (hT.rowSum_nonpos i)
      exact mul_nonpos_of_nonneg_of_nonpos he (le_of_lt hm_neg)
    rcases h_esc with hexit | ⟨j₀, hj₀C, hTj₀⟩
    · have hexit_strict : (-∑ j : Fin n, T i j) * m < 0 :=
        mul_neg_of_pos_of_neg (neg_pos.mpr hexit) hm_neg
      have htot : ((-T) *ᵥ x) i < 0 := by
        rw [hrow_decomp]
        linarith
      linarith [hx i]
    · have hj₀i : j₀ ≠ i := fun h => hj₀C (h ▸ hiC)
      have hterm_neg : (if j₀ = i then 0 else T i j₀ * (m - x j₀)) < 0 := by
        simp only [hj₀i, ite_false]
        exact mul_neg_of_pos_of_neg hTj₀ (sub_neg.mpr (hC_gt j₀ hj₀C))
      have hrest_nonpos :
          ∑ j ∈ Finset.univ.erase j₀, (if j = i then 0 else T i j * (m - x j)) ≤ 0 := by
        apply Finset.sum_nonpos
        intro j _
        by_cases hji : j = i
        · simp [hji]
        · simp only [hji, ite_false]
          exact mul_nonpos_of_nonneg_of_nonpos
            (hT.offDiag_nonneg i j (Ne.symm hji))
            (sub_nonpos.mpr (hi_min j (Finset.mem_univ j)))
      have hsplit : ∑ j : Fin n, (if j = i then 0 else T i j * (m - x j)) < 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        linarith
      have htot : ((-T) *ᵥ x) i < 0 := by
        rw [hrow_decomp]
        linarith
      linarith [hx i]

/-- Kernel triviality: `(-T) *ᵥ x = 0` implies `x = 0`. -/
theorem IsSubgenerator.eq_zero_of_neg_mulVec_eq_zero {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsSubgenerator T)
    {x : Fin n → ℝ} (hx : (-T) *ᵥ x = 0) : x = 0 := by
  have h1 : ∀ i, 0 ≤ x i := hT.nonneg_of_neg_mulVec_nonneg (fun i => by simp [hx])
  have h2 : ∀ i, 0 ≤ (-x) i := by
    apply hT.nonneg_of_neg_mulVec_nonneg
    intro i
    rw [Matrix.mulVec_neg, hx]
    simp
  ext i
  have ha := h1 i
  have hb := h2 i
  simp only [Pi.neg_apply, Pi.zero_apply] at hb ⊢
  linarith

/-- Right-inverse construction and nonsingularity of `-T`, together with entrywise nonnegativity
of `(-T)⁻¹`. -/
theorem IsSubgenerator.isUnit_neg_det_and_inv_nonneg {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsSubgenerator T) :
    IsUnit (-T).det ∧ ∀ i j : Fin n, 0 ≤ (-T)⁻¹ i j := by
  have hinj : Function.Injective (Matrix.mulVecLin (-T)) := by
    intro x y hxy
    have h0 : (-T) *ᵥ (x - y) = 0 := by
      change Matrix.mulVecLin (-T) (x - y) = 0
      rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hT.eq_zero_of_neg_mulVec_eq_zero h0)
  have hsurj : Function.Surjective (Matrix.mulVecLin (-T)) :=
    LinearMap.injective_iff_surjective.mp hinj
  choose cols hcols using fun j : Fin n => hsurj (Pi.single j (1 : ℝ))
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => cols j i
  have hAB : (-T) * B = 1 := by
    ext i j
    change ((-T) *ᵥ cols j) i = (1 : Matrix (Fin n) (Fin n) ℝ) i j
    rw [show (-T) *ᵥ cols j = Matrix.mulVecLin (-T) (cols j) from rfl, hcols j]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hunit : IsUnit (-T).det := Matrix.isUnit_det_of_right_inverse hAB
  have hinv_eq : (-T)⁻¹ = B := Matrix.inv_eq_right_inv hAB
  refine ⟨hunit, ?_⟩
  intro i j
  rw [hinv_eq]
  have hcol_nonneg : ∀ k : Fin n, 0 ≤ cols j k := by
    apply hT.nonneg_of_neg_mulVec_nonneg
    intro k
    rw [show (-T) *ᵥ cols j = Matrix.mulVecLin (-T) (cols j) from rfl, hcols j]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  exact hcol_nonneg i

theorem IsSubgenerator.isUnit_neg_det {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsSubgenerator T) : IsUnit (-T).det :=
  hT.isUnit_neg_det_and_inv_nonneg.1

theorem IsSubgenerator.neg_inv_nonneg {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsSubgenerator T) (i j : Fin n) :
    0 ≤ (-T)⁻¹ i j :=
  hT.isUnit_neg_det_and_inv_nonneg.2 i j

/-- Every state has strictly positive expected time to absorption `((-T)⁻¹ *ᵥ 1) i > 0`. -/
theorem IsSubgenerator.neg_inv_ones_pos {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsSubgenerator T) (i : Fin n) :
    0 < ((-T)⁻¹ *ᵥ onesVec n) i := by
  have h_le : 0 ≤ ((-T)⁻¹ *ᵥ onesVec n) i := by
    simp only [Matrix.mulVec, dotProduct, onesVec, mul_one]
    exact Finset.sum_nonneg (fun j _ => hT.neg_inv_nonneg i j)
  rcases lt_or_eq_of_le h_le with hpos | hzero
  · exact hpos
  · exfalso
    have hall_zero : ∀ j : Fin n, (-T)⁻¹ i j = 0 := by
      have hsum : ∑ j : Fin n, (-T)⁻¹ i j = 0 := by
        simpa [Matrix.mulVec, dotProduct, onesVec] using hzero.symm
      intro j
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hT.neg_inv_nonneg i k)).mp hsum j
        (Finset.mem_univ j)
    have h1 : ((-T)⁻¹ * (-T)) i i = 1 := by
      rw [Matrix.nonsing_inv_mul (-T) hT.isUnit_neg_det]
      simp
    have h0 : ((-T)⁻¹ * (-T)) i i = 0 := by
      simp [Matrix.mul_apply, hall_zero]
    linarith

/-! ### Directed Cycles and Upper-Triangular Acyclicity -/

/-- Positive-rate directed walk of length `L` in `T` (off-diagonal transitions `i ≠ j`, `T i j > 0`). -/
def HasPosWalk {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : ℕ → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | L + 1, u, w => ∃ v : Fin n, HasPosWalk T L u v ∧ v ≠ w ∧ 0 < T v w

lemma HasPosWalk.trans {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    {L₁ L₂ : ℕ} {u v w : Fin n}
    (h₁ : HasPosWalk T L₁ u v) (h₂ : HasPosWalk T L₂ v w) :
    HasPosWalk T (L₁ + L₂) u w := by
  induction L₂ generalizing w with
  | zero =>
      subst h₂
      simpa using h₁
  | succ L₂ ih =>
      rcases h₂ with ⟨z, hz, hzw, hT⟩
      exact ⟨z, ih hz, hzw, hT⟩

/-- A matrix `T` has no directed cycle among transient states if there is no closed positive-rate
off-diagonal walk of positive length. -/
def NoDirectedCycle {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (L : ℕ), 1 ≤ L → ∀ u : Fin n, ¬ HasPosWalk T L u u

/-- A matrix `T` is acyclic (admits a topological state ordering) if some permutation `σ` puts all
positive off-diagonal transitions strictly above the diagonal (`σ i ≤ σ j`). -/
def IsAcyclic {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ σ : Perm (Fin n), ∀ i j : Fin n, σ j < σ i → T i j ≤ 0

lemma IsSubgenerator.acyclic_zero_below {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsSubgenerator T) {σ : Perm (Fin n)}
    (hσ : ∀ i j : Fin n, σ j < σ i → T i j ≤ 0) (i j : Fin n) (hlt : σ j < σ i) :
    T i j = 0 := by
  have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
  exact le_antisymm (hσ i j hlt) (hT.offDiag_nonneg i j hne)

lemma hasPosWalk_le_card_of_noDirectedCycle {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hnc : NoDirectedCycle T) :
    ∀ (L : ℕ) {u v : Fin n}, HasPosWalk T L u v → ∃ L' ≤ n, HasPosWalk T L' u v := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
      intro u v hw
      by_cases hLn : L ≤ n
      · exact ⟨L, hLn, hw⟩
      · push Not at hLn
        have hex_seq : ∃ seq : Fin (L + 1) → Fin n,
            seq ⟨0, Nat.zero_lt_succ L⟩ = u ∧
            seq ⟨L, Nat.lt_succ_self L⟩ = v ∧
            ∀ k : Fin L, seq k.castSucc ≠ seq k.succ ∧ 0 < T (seq k.castSucc) (seq k.succ) := by
          clear ih hLn hnc
          induction L generalizing v with
          | zero =>
              subst hw
              refine ⟨fun _ => u, rfl, rfl, fun k => Fin.elim0 k⟩
          | succ m ihm =>
              rcases hw with ⟨z, hwalk, hzv, hTzv⟩
              rcases ihm hwalk with ⟨s0, hs0_start, hs0_end, hs0_step⟩
              let seq : Fin (m + 2) → Fin n := Fin.lastCases v s0
              refine ⟨seq, ?_, ?_, ?_⟩
              · change Fin.lastCases v s0 (Fin.castSucc ⟨0, Nat.zero_lt_succ m⟩) = u
                rw [Fin.lastCases_castSucc]
                exact hs0_start
              · change Fin.lastCases v s0 (Fin.last (m + 1)) = v
                exact Fin.lastCases_last
              · intro k
                refine Fin.lastCases ?_ ?_ k
                · have hleft : seq (Fin.last m).castSucc = z := by
                    change Fin.lastCases v s0 (Fin.castSucc (Fin.last m)) = z
                    rw [Fin.lastCases_castSucc]
                    exact hs0_end
                  have hright : seq (Fin.last m).succ = v := by
                    change Fin.lastCases v s0 (Fin.last (m + 1)) = v
                    exact Fin.lastCases_last
                  rw [hleft, hright]
                  exact ⟨hzv, hTzv⟩
                · intro k₀
                  have hleft : seq k₀.castSucc.castSucc = s0 k₀.castSucc :=
                    Fin.lastCases_castSucc k₀.castSucc
                  have hright : seq k₀.castSucc.succ = s0 k₀.succ := by
                    have hcs : k₀.castSucc.succ = k₀.succ.castSucc := by ext; rfl
                    rw [hcs]
                    exact Fin.lastCases_castSucc k₀.succ
                  rw [hleft, hright]
                  exact hs0_step k₀
        rcases hex_seq with ⟨seq, _, _, hstep⟩
        have hcard : Fintype.card (Fin n) < Fintype.card (Fin (L + 1)) := by
          simp only [Fintype.card_fin]
          omega
        obtain ⟨a, b, hab_ne, hab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt seq hcard
        wlog hab_lt : a < b generalizing a b
        · exact this b a hab_ne.symm hab_eq.symm (lt_of_le_of_ne (not_lt.mp hab_lt) hab_ne.symm)
        have subwalk : ∀ (p q : ℕ) (hq : q ≤ L) (hpq : p ≤ q),
            HasPosWalk T (q - p) (seq ⟨p, Nat.lt_succ_of_le (le_trans hpq hq)⟩)
              (seq ⟨q, Nat.lt_succ_of_le hq⟩) := by
          intro p q hq hpq
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
          rw [Nat.add_sub_cancel_left]
          induction d with
          | zero => exact rfl
          | succ d ihd =>
              have hpd : p + d < L := by omega
              have hprev := ihd (le_of_lt hpd) (Nat.le_add_right p d)
              have hst := hstep ⟨p + d, hpd⟩
              exact ⟨seq ⟨p + d, Nat.lt_succ_of_le (le_of_lt hpd)⟩, hprev, hst.1, hst.2⟩
        have hcycle := subwalk a.1 b.1 (by omega) (le_of_lt hab_lt)
        have ha_eq : seq ⟨a.1, by omega⟩ = seq a := rfl
        have hb_eq : seq ⟨b.1, by omega⟩ = seq b := rfl
        rw [ha_eq, hb_eq, ← hab_eq] at hcycle
        exact False.elim (hnc (b.1 - a.1) (by omega) (seq a) hcycle)

/-- Exact equivalence between topological acyclicity and absence of directed cycles. -/
theorem isAcyclic_iff_noDirectedCycle {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    IsAcyclic T ↔ NoDirectedCycle T := by
  constructor
  · rintro ⟨σ, hσ⟩ L hL u hw
    have hmono : ∀ (m : ℕ) {x y : Fin n}, 1 ≤ m → HasPosWalk T m x y → σ x < σ y := by
      intro m
      induction m with
      | zero => intro _ _ hm; omega
      | succ m ihm =>
          intro x y _ hwalk
          rcases hwalk with ⟨z, hxz, hzy, hTzy⟩
          have hzy_lt : σ z < σ y := by
            by_contra hnot
            have hle : σ y ≤ σ z := not_lt.mp hnot
            rcases eq_or_lt_of_le hle with heq | hlt
            · exact hzy (σ.injective heq.symm)
            · linarith [hσ z y hlt]
          rcases Nat.eq_zero_or_pos m with rfl | hmpos
          · subst hxz; exact hzy_lt
          · exact lt_trans (ihm hmpos hxz) hzy_lt
    exact lt_irrefl (σ u) (hmono L hL hw)
  · intro hnc
    classical
    let reachSet : Fin n → Finset (Fin n) := fun u =>
      Finset.univ.filter (fun v => ∃ L ≤ n, HasPosWalk T L u v)
    let key : Fin n → OrderDual ℕ := fun u => OrderDual.toDual (reachSet u).card
    let τ : Perm (Fin n) := Tuple.sort key
    refine ⟨τ.symm, ?_⟩
    intro i j hlt
    by_cases hij : i = j
    · subst hij; exact False.elim (lt_irrefl _ hlt)
    · by_contra hpos
      push Not at hpos
      have hsub : reachSet j ⊆ reachSet i := by
        intro v hv
        simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rcases hv with ⟨L, _, hw⟩
        have hstep1 : HasPosWalk T 1 i j := ⟨i, rfl, hij, hpos⟩
        exact hasPosWalk_le_card_of_noDirectedCycle hnc (1 + L) (hstep1.trans hw)
      have hi_in : i ∈ reachSet i := by
        simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨0, Nat.zero_le n, rfl⟩
      have hi_not : i ∉ reachSet j := by
        simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨L, _, hw⟩
        have hstep1 : HasPosWalk T 1 i j := ⟨i, rfl, hij, hpos⟩
        exact hnc (1 + L) (by omega) i (hstep1.trans hw)
      have hcard_lt : (reachSet j).card < (reachSet i).card :=
        Finset.card_lt_card ⟨hsub, fun h_rev => hi_not (h_rev hi_in)⟩
      have hmono : key (τ (τ.symm j)) ≤ key (τ (τ.symm i)) :=
        Tuple.monotone_sort key (le_of_lt hlt)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hmono
      exact Nat.not_le_of_gt hcard_lt hmono

/-! ### Phase-Type Representations, Raw Moments, Scaling, and Order Predicates -/

/-- A phase-type representation of order `n`, allowing an optional initial atom `1 - ∑ α_i` at `0`. -/
structure PHRep (n : ℕ) where
  α : Fin n → ℝ
  T : Matrix (Fin n) (Fin n) ℝ
  α_nonneg : ∀ i : Fin n, 0 ≤ α i
  α_sum_le_one : ∑ i : Fin n, α i ≤ 1
  subgen : IsSubgenerator T

namespace PHRep

/-- Atom-free initial law: total initial mass on transient states is `1`. -/
def IsAtomFree {n : ℕ} (P : PHRep n) : Prop :=
  ∑ i : Fin n, P.α i = 1

/-- State-conditioned `k`-th raw moment vector `k! ((-T)⁻ᵏ *ᵥ 1)`. -/
noncomputable def momentVec {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : ℕ → (Fin n → ℝ)
  | 0 => onesVec n
  | k + 1 => ((k + 1 : ℝ)) • ((-T)⁻¹ *ᵥ momentVec T k)

lemma neg_mulVec_momentVec {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsSubgenerator T) (k : ℕ) :
    (-T) *ᵥ momentVec T (k + 1) = ((k + 1 : ℝ)) • momentVec T k := by
  simp only [momentVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (-T) hT.isUnit_neg_det]
  rw [Matrix.one_mulVec]

lemma momentVec_nonneg {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsSubgenerator T) (k : ℕ) (i : Fin n) :
    0 ≤ momentVec T k i := by
  induction k generalizing i with
  | zero => simp [momentVec, onesVec]
  | succ k ih =>
      simp only [momentVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg (fun j _ => mul_nonneg (hT.neg_inv_nonneg i j) (ih j))

lemma momentVec_pos {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsSubgenerator T) (k : ℕ) (i : Fin n) :
    0 < momentVec T k i := by
  induction k generalizing i with
  | zero => simp [momentVec, onesVec]
  | succ k ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Fin.elim0 i
      · have h_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        obtain ⟨j_min, _, hj_min⟩ := Finset.exists_min_image Finset.univ (momentVec T k) h_univ
        have hmin_pos : 0 < momentVec T k j_min := ih j_min
        have h_ge : momentVec T k j_min * ((-T)⁻¹ *ᵥ onesVec n) i ≤
            ((-T)⁻¹ *ᵥ momentVec T k) i := by
          simp only [Matrix.mulVec, dotProduct, onesVec, mul_one, Finset.mul_sum]
          apply Finset.sum_le_sum
          intro j _
          rw [mul_comm (momentVec T k j_min)]
          exact mul_le_mul_of_nonneg_left (hj_min j (Finset.mem_univ j)) (hT.neg_inv_nonneg i j)
        simp only [momentVec, Pi.smul_apply, smul_eq_mul]
        apply mul_pos (by positivity)
        exact lt_of_lt_of_le (mul_pos hmin_pos (hT.neg_inv_ones_pos i)) h_ge

/-- The `k`-th raw moment `E[X^k]` of `P : PHRep n` (`1` at `k = 0`, `α ⬝ᵥ momentVec T k` for `k ≥ 1`). -/
noncomputable def rawMoment {n : ℕ} (P : PHRep n) : ℕ → ℝ
  | 0 => 1
  | k + 1 => P.α ⬝ᵥ momentVec P.T (k + 1)

noncomputable abbrev m1 {n : ℕ} (P : PHRep n) : ℝ := P.rawMoment 1
noncomputable abbrev m2 {n : ℕ} (P : PHRep n) : ℝ := P.rawMoment 2
noncomputable abbrev m3 {n : ℕ} (P : PHRep n) : ℝ := P.rawMoment 3

lemma m1_nonneg {n : ℕ} (P : PHRep n) : 0 ≤ P.m1 := by
  simp only [m1, rawMoment, dotProduct]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (P.α_nonneg i) (momentVec_nonneg P.subgen 1 i))

lemma m1_pos_iff {n : ℕ} (P : PHRep n) : 0 < P.m1 ↔ ∃ i : Fin n, 0 < P.α i := by
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hall : ∀ i, P.α i = 0 := fun i => le_antisymm (hnone i) (P.α_nonneg i)
    have hz : P.m1 = 0 := by simp [m1, rawMoment, dotProduct, hall]
    linarith
  · rintro ⟨i₀, hi₀⟩
    simp only [m1, rawMoment, dotProduct]
    have hterm : 0 < P.α i₀ * momentVec P.T 1 i₀ :=
      mul_pos hi₀ (momentVec_pos P.subgen 1 i₀)
    have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, P.α i * momentVec P.T 1 i :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (P.α_nonneg i) (momentVec_nonneg P.subgen 1 i))
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    linarith

lemma atomFree_pos_order {n : ℕ} (P : PHRep n) (haf : P.IsAtomFree) : 1 ≤ n := by
  by_contra h0
  have hn0 : n = 0 := by omega
  subst hn0
  simp [IsAtomFree] at haf

lemma atomFree_m1_pos {n : ℕ} (P : PHRep n) (haf : P.IsAtomFree) : 0 < P.m1 := by
  rw [m1_pos_iff]
  by_contra hnone
  push Not at hnone
  have hall : ∀ i, P.α i = 0 := fun i => le_antisymm (hnone i) (P.α_nonneg i)
  have hsum : ∑ i : Fin n, P.α i = 0 := by simp [hall]
  rw [haf] at hsum
  norm_num at hsum

/-- Positive time rescaling `X ↦ c X` (`T ↦ c⁻¹ • T`), scaling `m_k` by `c^k`. -/
noncomputable def scale {n : ℕ} (P : PHRep n) (c : ℝ) (hc : 0 < c) : PHRep n where
  α := P.α
  T := c⁻¹ • P.T
  α_nonneg := P.α_nonneg
  α_sum_le_one := P.α_sum_le_one
  subgen := by
    have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hcinv (P.subgen.diag_neg i)
    · intro i j hij
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (le_of_lt hcinv) (P.subgen.offDiag_nonneg i j hij)
    · intro i
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hcinv) (P.subgen.rowSum_nonpos i)
    · intro C hC
      obtain ⟨i, hiC, hesc⟩ := P.subgen.noClosedSubset C hC
      refine ⟨i, hiC, ?_⟩
      rcases hesc with hexit | ⟨j, hjC, hTij⟩
      · left
        simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        exact mul_neg_of_pos_of_neg hcinv hexit
      · right
        refine ⟨j, hjC, ?_⟩
        simp only [Matrix.smul_apply, smul_eq_mul]
        exact mul_pos hcinv hTij

lemma momentVec_scale {n : ℕ} (P : PHRep n) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    momentVec (c⁻¹ • P.T) k = (c ^ k) • momentVec P.T k := by
  have hinv : (-(c⁻¹ • P.T))⁻¹ = c • (-P.T)⁻¹ := by
    have hmul : (-(c⁻¹ • P.T)) * (c • (-P.T)⁻¹) = 1 := by
      rw [← smul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        inv_mul_cancel₀ (ne_of_gt hc), one_smul,
        Matrix.mul_nonsing_inv (-P.T) P.subgen.isUnit_neg_det]
    exact Matrix.inv_eq_right_inv hmul
  induction k with
  | zero => simp [momentVec]
  | succ k ih =>
      simp only [momentVec, hinv, ih, Matrix.smul_mulVec, Matrix.mulVec_smul]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, pow_succ]
      ring

lemma scale_m1 {n : ℕ} (P : PHRep n) {c : ℝ} (hc : 0 < c) :
    (P.scale c hc).m1 = c * P.m1 := by
  simp only [m1, rawMoment, scale, momentVec_scale P hc 1, pow_one, dotProduct_smul, smul_eq_mul]

lemma scale_m2 {n : ℕ} (P : PHRep n) {c : ℝ} (hc : 0 < c) :
    (P.scale c hc).m2 = c ^ 2 * P.m2 := by
  simp only [m2, rawMoment, scale, momentVec_scale P hc 2, dotProduct_smul, smul_eq_mul]

lemma scale_m3 {n : ℕ} (P : PHRep n) {c : ℝ} (hc : 0 < c) :
    (P.scale c hc).m3 = c ^ 3 * P.m3 := by
  simp only [m3, rawMoment, scale, momentVec_scale P hc 3, dotProduct_smul, smul_eq_mul]

lemma scale_isAtomFree {n : ℕ} (P : PHRep n) {c : ℝ} (hc : 0 < c) :
    (P.scale c hc).IsAtomFree ↔ P.IsAtomFree := Iff.rfl

lemma scale_isAcyclic {n : ℕ} (P : PHRep n) {c : ℝ} (hc : 0 < c) :
    IsAcyclic (P.scale c hc).T ↔ IsAcyclic P.T := by
  have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, fun i j hlt => ?_⟩
    have h := hσ i j hlt
    simp only [scale, Matrix.smul_apply, smul_eq_mul] at h
    exact nonpos_of_mul_nonpos_right h hcinv
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, fun i j hlt => ?_⟩
    simp only [scale, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hcinv) (hσ i j hlt)

/-- Zero-thinning `α ↦ s • α` (`0 ≤ s ≤ 1`), multiplying all positive-order raw moments by `s`. -/
def thin {n : ℕ} (P : PHRep n) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : PHRep n where
  α := s • P.α
  T := P.T
  α_nonneg := fun i => mul_nonneg hs0 (P.α_nonneg i)
  α_sum_le_one := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    calc
      s * ∑ i, P.α i ≤ s * 1 :=
        mul_le_mul_of_nonneg_left P.α_sum_le_one hs0
      _ ≤ 1 := by linarith
  subgen := P.subgen

lemma thin_rawMoment_succ {n : ℕ} (P : PHRep n) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (k : ℕ) :
    (P.thin s hs0 hs1).rawMoment (k + 1) = s * P.rawMoment (k + 1) := by
  simp [rawMoment, thin, smul_dotProduct]

/-- Relabeling states by `σ : Perm (Fin n)` (`i_new ↦ σ i_new`), preserving moments, atom-freeness,
and acyclicity. -/
def reindex {n : ℕ} (P : PHRep n) (σ : Perm (Fin n)) : PHRep n where
  α := fun i => P.α (σ i)
  T := fun i j => P.T (σ i) (σ j)
  α_nonneg := fun i => P.α_nonneg (σ i)
  α_sum_le_one := by
    rw [Equiv.sum_comp σ]
    exact P.α_sum_le_one
  subgen := by
    refine ⟨fun i => P.subgen.diag_neg (σ i),
      fun i j hij => P.subgen.offDiag_nonneg (σ i) (σ j) (σ.injective.ne hij),
      fun i => ?_, ?_⟩
    · rw [Equiv.sum_comp σ]
      exact P.subgen.rowSum_nonpos (σ i)
    · intro C hC
      let C' : Finset (Fin n) := C.map σ.toEmbedding
      obtain ⟨i', hi'C', hesc⟩ := P.subgen.noClosedSubset C' (hC.map)
      rcases Finset.mem_map.mp hi'C' with ⟨i, hiC, rfl⟩
      refine ⟨i, hiC, ?_⟩
      rcases hesc with hexit | ⟨j', hj'C', hT⟩
      · left
        rw [Equiv.sum_comp σ]
        exact hexit
      · right
        refine ⟨σ.symm j', ?_, ?_⟩
        · intro hmem
          apply hj'C'
          rw [show j' = σ (σ.symm j') from (Equiv.apply_symm_apply σ j').symm]
          exact Finset.mem_map_of_mem σ.toEmbedding hmem
        · simpa using hT

lemma momentVec_reindex {n : ℕ} (P : PHRep n) (σ : Perm (Fin n)) (k : ℕ) :
    momentVec (P.reindex σ).T k = fun i => momentVec P.T k (σ i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hlhs := neg_mulVec_momentVec (P.reindex σ).subgen k
      have hrhs : (-(P.reindex σ).T) *ᵥ (fun i => momentVec P.T (k + 1) (σ i)) =
          ((k + 1 : ℝ)) • momentVec (P.reindex σ).T k := by
        rw [ih]
        ext i
        have hi := congrFun (neg_mulVec_momentVec P.subgen k) (σ i)
        simp only [reindex, Matrix.mulVec, dotProduct, Matrix.neg_apply, Pi.smul_apply] at hi ⊢
        rw [← hi]
        exact Equiv.sum_comp σ (fun j => -P.T (σ i) j * momentVec P.T (k + 1) j)
      have hdiff : (-(P.reindex σ).T) *ᵥ
          (momentVec (P.reindex σ).T (k + 1) - fun i => momentVec P.T (k + 1) (σ i)) = 0 := by
        rw [Matrix.mulVec_sub, hlhs, hrhs, sub_self]
      exact sub_eq_zero.mp ((P.reindex σ).subgen.eq_zero_of_neg_mulVec_eq_zero hdiff)

lemma reindex_rawMoment {n : ℕ} (P : PHRep n) (σ : Perm (Fin n)) (k : ℕ) :
    (P.reindex σ).rawMoment k = P.rawMoment k := by
  cases k with
  | zero => rfl
  | succ k =>
      simp only [rawMoment, momentVec_reindex]
      unfold reindex
      dsimp only
      unfold dotProduct
      exact Equiv.sum_comp σ (fun i => P.α i * momentVec P.T (k + 1) i)

lemma reindex_isAtomFree {n : ℕ} (P : PHRep n) (σ : Perm (Fin n)) :
    (P.reindex σ).IsAtomFree ↔ P.IsAtomFree := by
  simp only [IsAtomFree, reindex]
  rw [Equiv.sum_comp σ]

end PHRep

/-! ### Initial-Atom Conventions and Minimal Order Predicates -/

/-- Under `allowAtom = true`, any initial sub-probability `∑ α_i ≤ 1` is permitted;
under `allowAtom = false`, the initial law must be atom-free (`∑ α_i = 1`). -/
def AdmissibleInit (allowAtom : Bool) {n : ℕ} (P : PHRep n) : Prop :=
  if allowAtom then True else P.IsAtomFree

/-- Three-moment realizability by a phase-type representation of order `n`. -/
def MatchesPH (allowAtom : Bool) (n : ℕ) (μ₁ μ₂ μ₃ : ℝ) : Prop :=
  ∃ P : PHRep n, AdmissibleInit allowAtom P ∧ P.m1 = μ₁ ∧ P.m2 = μ₂ ∧ P.m3 = μ₃

/-- Three-moment realizability by an acyclic phase-type representation of order `n`. -/
def MatchesAPH (allowAtom : Bool) (n : ℕ) (μ₁ μ₂ μ₃ : ℝ) : Prop :=
  ∃ P : PHRep n, AdmissibleInit allowAtom P ∧ IsAcyclic P.T ∧
    P.m1 = μ₁ ∧ P.m2 = μ₂ ∧ P.m3 = μ₃

/-- Minimal PH order `n` for a positive-mean three-moment triple `(μ₁, μ₂, μ₃)`. -/
def IsMinPHOrder (allowAtom : Bool) (n : ℕ) (μ₁ μ₂ μ₃ : ℝ) : Prop :=
  0 < μ₁ ∧ MatchesPH allowAtom n μ₁ μ₂ μ₃ ∧
    ∀ m : ℕ, m < n → ¬ MatchesPH allowAtom m μ₁ μ₂ μ₃

/-- Minimal APH order `n` for a positive-mean three-moment triple `(μ₁, μ₂, μ₃)`. -/
def IsMinAPHOrder (allowAtom : Bool) (n : ℕ) (μ₁ μ₂ μ₃ : ℝ) : Prop :=
  0 < μ₁ ∧ MatchesAPH allowAtom n μ₁ μ₂ μ₃ ∧
    ∀ m : ℕ, m < n → ¬ MatchesAPH allowAtom m μ₁ μ₂ μ₃

lemma matchesAPH_imp_matchesPH {allowAtom : Bool} {n : ℕ} {μ₁ μ₂ μ₃ : ℝ}
    (h : MatchesAPH allowAtom n μ₁ μ₂ μ₃) : MatchesPH allowAtom n μ₁ μ₂ μ₃ := by
  rcases h with ⟨P, hadm, _, h1, h2, h3⟩
  exact ⟨P, hadm, h1, h2, h3⟩

lemma matchesPH_false_imp_true {n : ℕ} {μ₁ μ₂ μ₃ : ℝ}
    (h : MatchesPH false n μ₁ μ₂ μ₃) : MatchesPH true n μ₁ μ₂ μ₃ := by
  rcases h with ⟨P, _, h1, h2, h3⟩
  exact ⟨P, trivial, h1, h2, h3⟩

lemma matchesAPH_false_imp_true {n : ℕ} {μ₁ μ₂ μ₃ : ℝ}
    (h : MatchesAPH false n μ₁ μ₂ μ₃) : MatchesAPH true n μ₁ μ₂ μ₃ := by
  rcases h with ⟨P, _, hacyc, h1, h2, h3⟩
  exact ⟨P, trivial, hacyc, h1, h2, h3⟩

/-- Padding a representation of order `m` with `k` unused absorbing rate-1 states lifts `MatchesPH`
and `MatchesAPH` monotonically to `m + k`. -/
def padStates {m k : ℕ} (P : PHRep m) : PHRep (m + k) where
  α := Fin.append P.α (fun _ : Fin k => 0)
  T := fun i j =>
    Fin.addCases
      (fun i₁ => Fin.addCases (fun j₁ => P.T i₁ j₁) (fun _ => 0) j)
      (fun i₂ => Fin.addCases (fun _ => 0) (fun j₂ => if i₂ = j₂ then -1 else 0) j)
      i
  α_nonneg := by
    intro i
    refine Fin.addCases (fun i₁ => ?_) (fun _ => ?_) i
    · simp [Fin.append_left, P.α_nonneg i₁]
    · simp [Fin.append_right]
  α_sum_le_one := by
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right, P.α_sum_le_one]
  subgen := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · simp [P.subgen.diag_neg i₁]
      · simp
    · intro i j hij
      revert hij
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · refine Fin.addCases (fun j₁ => ?_) (fun _ => ?_) j
        · intro hij
          simp only [Fin.addCases_left]
          exact P.subgen.offDiag_nonneg i₁ j₁ (fun h => hij (congrArg (Fin.castAdd k) h))
        · intro _; simp
      · refine Fin.addCases (fun _ => ?_) (fun j₂ => ?_) j
        · intro _; simp
        · intro hij
          simp only [Fin.addCases_right]
          have hne : i₂ ≠ j₂ := fun h => hij (congrArg (Fin.natAdd m) h)
          simp [hne]
    · intro i
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · rw [Fin.sum_univ_add]
        simp [P.subgen.rowSum_nonpos i₁]
      · rw [Fin.sum_univ_add]
        simp
    · intro C hC
      by_cases hex2 : ∃ i₂ : Fin k, Fin.natAdd m i₂ ∈ C
      · rcases hex2 with ⟨i₂, hi₂C⟩
        refine ⟨Fin.natAdd m i₂, hi₂C, Or.inl ?_⟩
        rw [Fin.sum_univ_add]
        simp
      · push Not at hex2
        let C₁ : Finset (Fin m) := Finset.univ.filter (fun i₁ => Fin.castAdd k i₁ ∈ C)
        have hC₁ : C₁.Nonempty := by
          rcases hC with ⟨x, hx⟩
          refine Fin.addCases (fun i₁ hi₁ => ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩⟩)
            (fun i₂ hi₂ => False.elim (hex2 i₂ hi₂)) x hx
        obtain ⟨i₁, hi₁C₁, hesc⟩ := P.subgen.noClosedSubset C₁ hC₁
        refine ⟨Fin.castAdd k i₁, (Finset.mem_filter.mp hi₁C₁).2, ?_⟩
        rcases hesc with hexit | ⟨j₁, hj₁, hT⟩
        · left
          rw [Fin.sum_univ_add]
          simpa using hexit
        · right
          refine ⟨Fin.castAdd k j₁, ?_, ?_⟩
          · intro hmem
            exact hj₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
          · simpa using hT

lemma padStates_momentVec_left {m k : ℕ} (P : PHRep m) (r : ℕ) :
    PHRep.momentVec (padStates (k := k) P).T r =
      Fin.append (PHRep.momentVec P.T r) (fun _ => (Nat.factorial r : ℝ)) := by
  induction r with
  | zero =>
      ext x
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) x <;>
        simp [PHRep.momentVec, onesVec, Fin.append_left, Fin.append_right]
  | succ r ih =>
      have hlhs := PHRep.neg_mulVec_momentVec (padStates (k := k) P).subgen r
      have hrhs : (-(padStates (k := k) P).T) *ᵥ
          Fin.append (PHRep.momentVec P.T (r + 1)) (fun _ => (Nat.factorial (r + 1) : ℝ)) =
          ((r + 1 : ℝ)) • PHRep.momentVec (padStates (k := k) P).T r := by
        rw [ih]
        ext x
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) x
        · have hi₁ := congrFun (PHRep.neg_mulVec_momentVec P.subgen r) i₁
          simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Pi.smul_apply] at hi₁ ⊢
          rw [Fin.sum_univ_add]
          simpa [padStates, Fin.append_left, Fin.append_right] using hi₁
        · simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Pi.smul_apply]
          rw [Fin.sum_univ_add]
          simp [padStates, Fin.append_left, Fin.append_right, Nat.factorial_succ]
      have hdiff : (-(padStates (k := k) P).T) *ᵥ
          (PHRep.momentVec (padStates (k := k) P).T (r + 1) -
            Fin.append (PHRep.momentVec P.T (r + 1)) (fun _ => (Nat.factorial (r + 1) : ℝ))) = 0 := by
        rw [Matrix.mulVec_sub, hlhs, hrhs, sub_self]
      exact sub_eq_zero.mp ((padStates (k := k) P).subgen.eq_zero_of_neg_mulVec_eq_zero hdiff)

lemma padStates_rawMoment {m k : ℕ} (P : PHRep m) (r : ℕ) :
    (padStates (k := k) P).rawMoment r = P.rawMoment r := by
  cases r with
  | zero => rfl
  | succ r =>
      simp only [PHRep.rawMoment, padStates_momentVec_left]
      unfold padStates
      dsimp only
      unfold dotProduct
      rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right]

lemma padStates_isAtomFree {m k : ℕ} (P : PHRep m) :
    (padStates (k := k) P).IsAtomFree ↔ P.IsAtomFree := by
  simp only [PHRep.IsAtomFree, padStates]
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

lemma padStates_isAcyclic {m k : ℕ} (P : PHRep m) (hacyc : IsAcyclic P.T) :
    IsAcyclic (padStates (k := k) P).T := by
  rw [isAcyclic_iff_noDirectedCycle] at hacyc ⊢
  intro L hL u hw
  have hstay : ∀ (r : ℕ) {x y : Fin (m + k)}, 1 ≤ r →
      HasPosWalk (padStates (k := k) P).T r x y →
      ∃ i₁ j₁ : Fin m, x = Fin.castAdd k i₁ ∧ y = Fin.castAdd k j₁ ∧ HasPosWalk P.T r i₁ j₁ := by
    intro r
    induction r with
    | zero => intro _ _ hr; omega
    | succ r ihr =>
        intro x y _ hwalk
        rcases hwalk with ⟨z, hxz, hzy, hTzy⟩
        have hzy_left : ∃ z₁ y₁ : Fin m,
            z = Fin.castAdd k z₁ ∧ y = Fin.castAdd k y₁ ∧ z₁ ≠ y₁ ∧ 0 < P.T z₁ y₁ := by
          revert hzy hTzy
          refine Fin.addCases (fun z₁ => ?_) (fun z₂ => ?_) z
          · refine Fin.addCases (fun y₁ => ?_) (fun y₂ => ?_) y
            · intro h1 h2
              refine ⟨z₁, y₁, rfl, rfl, fun h => h1 (congrArg (Fin.castAdd k) h), ?_⟩
              simpa [padStates] using h2
            · intro _ h2
              simp [padStates] at h2
          · refine Fin.addCases (fun _ => ?_) (fun y₂ => ?_) y
            · intro _ h2
              simp [padStates] at h2
            · intro h1 h2
              have hne : z₂ ≠ y₂ := fun h => h1 (congrArg (Fin.natAdd m) h)
              simp [padStates, hne] at h2
        rcases hzy_left with ⟨z₁, y₁, rfl, rfl, hzy₁, hT₁⟩
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · subst hxz
          exact ⟨z₁, y₁, rfl, rfl, ⟨z₁, rfl, hzy₁, hT₁⟩⟩
        · obtain ⟨i₁, z₁', hx_eq, hz_eq, hw₁⟩ := ihr hrpos hxz
          have hzz : z₁' = z₁ := (Fin.castAdd_injective m k hz_eq).symm
          subst hzz
          exact ⟨i₁, y₁, hx_eq, rfl, ⟨z₁', hw₁, hzy₁, hT₁⟩⟩
  obtain ⟨i₁, j₁, hu₁, hu₂, hw₁⟩ := hstay L hL hw
  have hij : i₁ = j₁ := Fin.castAdd_injective m k (hu₁.symm.trans hu₂)
  subst hij
  exact hacyc L hL i₁ hw₁

lemma matchesPH_mono {allowAtom : Bool} {m n : ℕ} (hmn : m ≤ n) {μ₁ μ₂ μ₃ : ℝ}
    (h : MatchesPH allowAtom m μ₁ μ₂ μ₃) : MatchesPH allowAtom n μ₁ μ₂ μ₃ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rcases h with ⟨P, hadm, h1, h2, h3⟩
  refine ⟨padStates (k := k) P, ?_, ?_, ?_, ?_⟩
  · cases allowAtom
    · simpa [AdmissibleInit, padStates_isAtomFree] using hadm
    · trivial
  · exact (padStates_rawMoment P 1).trans h1
  · exact (padStates_rawMoment P 2).trans h2
  · exact (padStates_rawMoment P 3).trans h3

lemma matchesAPH_mono {allowAtom : Bool} {m n : ℕ} (hmn : m ≤ n) {μ₁ μ₂ μ₃ : ℝ}
    (h : MatchesAPH allowAtom m μ₁ μ₂ μ₃) : MatchesAPH allowAtom n μ₁ μ₂ μ₃ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rcases h with ⟨P, hadm, hacyc, h1, h2, h3⟩
  refine ⟨padStates (k := k) P, ?_, padStates_isAcyclic P hacyc, ?_, ?_, ?_⟩
  · cases allowAtom
    · simpa [AdmissibleInit, padStates_isAtomFree] using hadm
    · trivial
  · exact (padStates_rawMoment P 1).trans h1
  · exact (padStates_rawMoment P 2).trans h2
  · exact (padStates_rawMoment P 3).trans h3

end TruthMines.CyclicPhaseMomentMatching
