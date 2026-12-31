module

public import TruthMines.Core.Analysis.WeightedVariance
public import TruthMines.Results.CyclicPhaseMomentMatching.Representation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-!
# Aldous–Shepp Variance Bound, Third-Moment Ratio Bound, and Equality Cases

First-return block Schur elimination and Doob `h`-transform matrix similarity for arbitrary finite
CTMC phase-type representations `P : PHRep n`, establishing for every `n ≥ 1` with `P.m1 > 0`:
1. `((n + 1) / n) * P.m1 ^ 2 ≤ P.m2` (Aldous–Shepp variance theorem),
2. `((n + 2) / (n + 1)) * P.m2 ^ 2 ≤ P.m1 * P.m3` (third-moment ratio inequality),
3. Exact moment-equality characterizations via `n`-phase Erlang and zero-thinned `n`-phase Erlang.
-/

@[expose] public section

namespace TruthMines.Results.CyclicPhaseMomentMatching

open scoped BigOperators
open Matrix Equiv

/-! ### Explicit `n`-Phase Erlang Representation and Its First Three Moments -/

/-- Standard `n`-phase Erlang representation (`n ≥ 1`, total mean `mean > 0`): starts in state `0`
and traverses `n` serial phases each of rate `n / mean`. -/
noncomputable def erlangRep (n : ℕ) (hn : 1 ≤ n) (mean : ℝ) (hmean : 0 < mean) : PHRep n := by
  let rate : ℝ := (n : ℝ) / mean
  refine
    { α := fun i => if i.1 = 0 then 1 else 0
      T := fun i j =>
        if i = j then -rate
        else if j.1 = i.1 + 1 then rate
        else 0
      α_nonneg := fun i => by split_ifs <;> norm_num
      α_sum_le_one := ?_
      subgen := ?_ }
  · have h0 : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase Finset.univ _ h0]
    have hrest :
        ∑ x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), (if x.1 = 0 then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hne : x ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hx).1
      have hval : x.1 ≠ 0 := fun h => hne (Fin.ext h)
      simp [hval]
    simp [hrest]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hrate : 0 < rate := div_pos hn_pos hmean
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; simp [hrate]
    · intro i j hij
      simp only [hij, ite_false]
      split_ifs <;> linarith
    · intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [ite_true]
      by_cases hlast : i.1 + 1 < n
      · let nxt : Fin n := ⟨i.1 + 1, hlast⟩
        have hnxt_ne : nxt ≠ i := by
          intro h
          have hv : nxt.1 = i.1 := congrArg Fin.val h
          dsimp [nxt] at hv
          omega
        have hnxt_mem : nxt ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hnxt_ne, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hnxt_mem]
        have hzero : ∑ x ∈ (Finset.univ.erase i).erase nxt,
            (if i = x then -rate else if x.1 = i.1 + 1 then rate else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hne1 : x ≠ nxt := (Finset.mem_erase.mp hx).1
          have hne2 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hv1 : x.1 ≠ i.1 + 1 := fun h => hne1 (Fin.ext h)
          simp [Ne.symm hne2, hv1]
        have hnxt_val : (if i = nxt then -rate else if nxt.1 = i.1 + 1 then rate else 0) = rate := by
          simp [Ne.symm hnxt_ne, nxt]
        rw [hnxt_val, hzero]
        linarith
      · have hzero : ∑ x ∈ Finset.univ.erase i,
            (if i = x then -rate else if x.1 = i.1 + 1 then rate else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hne : x ≠ i := (Finset.mem_erase.mp hx).1
          have hv : x.1 ≠ i.1 + 1 := by omega
          simp [Ne.symm hne, hv]
        rw [hzero]
        linarith
    · intro C hC
      obtain ⟨i_max, hi_maxC, hmax⟩ := Finset.exists_max_image C Fin.val hC
      refine ⟨i_max, hi_maxC, ?_⟩
      by_cases hlast : i_max.1 + 1 < n
      · right
        let nxt : Fin n := ⟨i_max.1 + 1, hlast⟩
        have hnot : nxt ∉ C := by
          intro hmem
          have := hmax nxt hmem
          dsimp [nxt] at this
          omega
        have hne : i_max ≠ nxt := by
          intro h
          have hv : i_max.1 = nxt.1 := congrArg Fin.val h
          dsimp [nxt] at hv
          omega
        refine ⟨nxt, hnot, ?_⟩
        simp [hne, nxt, hrate]
      · left
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_max)]
        have hzero : ∑ x ∈ Finset.univ.erase i_max,
            (if i_max = x then -rate else if x.1 = i_max.1 + 1 then rate else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hne : x ≠ i_max := (Finset.mem_erase.mp hx).1
          have hv : x.1 ≠ i_max.1 + 1 := by omega
          simp [Ne.symm hne, hv]
        simp [hzero, hrate]

lemma erlangRep_isAtomFree (n : ℕ) (hn : 1 ≤ n) (mean : ℝ) (hmean : 0 < mean) :
    (erlangRep n hn mean hmean).IsAtomFree := by
  unfold PHRep.IsAtomFree erlangRep
  dsimp only
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
  have hrest :
      ∑ x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), (if x.1 = 0 then (1 : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hne : x ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hx).1
    have hv : x.1 ≠ 0 := fun h => hne (Fin.ext h)
    simp [hv]
  simp [hrest]

lemma erlangRep_isAcyclic (n : ℕ) (hn : 1 ≤ n) (mean : ℝ) (hmean : 0 < mean) :
    IsAcyclic (erlangRep n hn mean hmean).T := by
  refine ⟨1, ?_⟩
  intro i j hlt
  change j < i at hlt
  have hij : i ≠ j := ne_of_gt hlt
  have hval : j.1 ≠ i.1 + 1 := by omega
  simp [erlangRep, hij, hval]

private lemma erlang_neg_mulVec_row (n : ℕ) (hn : 1 ≤ n) (mean : ℝ) (hmean : 0 < mean)
    (v : Fin n → ℝ) (i : Fin n) :
    ((-(erlangRep n hn mean hmean).T) *ᵥ v) i =
      ((n : ℝ) / mean) *
        (v i - if h : i.1 + 1 < n then v ⟨i.1 + 1, h⟩ else 0) := by
  let rate : ℝ := (n : ℝ) / mean
  simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply]
  simp only [erlangRep]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [ite_true, neg_neg]
  by_cases hlast : i.1 + 1 < n
  · let nxt : Fin n := ⟨i.1 + 1, hlast⟩
    have hnxt_ne : nxt ≠ i := by
      intro h
      have hv : nxt.1 = i.1 := congrArg Fin.val h
      dsimp [nxt] at hv
      omega
    have hnxt_mem : nxt ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hnxt_ne, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hnxt_mem]
    have hzero : ∑ x ∈ (Finset.univ.erase i).erase nxt,
        -(if i = x then -((n : ℝ) / mean) else if x.1 = i.1 + 1 then (n : ℝ) / mean else 0) * v x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hne1 : x ≠ nxt := (Finset.mem_erase.mp hx).1
      have hne2 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hv1 : x.1 ≠ i.1 + 1 := fun h => hne1 (Fin.ext h)
      simp [Ne.symm hne2, hv1]
    simp only [hlast, dite_true, Ne.symm hnxt_ne, ite_false, hzero, add_zero]
    have hv : nxt.1 = i.1 + 1 := rfl
    simp only [hv, ite_true]
    dsimp [nxt]
    ring
  · have hzero : ∑ x ∈ Finset.univ.erase i,
        -(if i = x then -((n : ℝ) / mean) else if x.1 = i.1 + 1 then (n : ℝ) / mean else 0) * v x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hne : x ≠ i := (Finset.mem_erase.mp hx).1
      have hv : x.1 ≠ i.1 + 1 := by omega
      simp [Ne.symm hne, hv]
    simp only [hlast, dite_false, hzero, add_zero]
    ring

lemma erlangRep_moments (n : ℕ) (hn : 1 ≤ n) (mean : ℝ) (hmean : 0 < mean) :
    (erlangRep n hn mean hmean).m1 = mean ∧
    (erlangRep n hn mean hmean).m2 = ((n + 1 : ℝ) / n) * mean ^ 2 ∧
    (erlangRep n hn mean hmean).m3 =
      (((n + 1 : ℝ) * (n + 2 : ℝ)) / (n : ℝ) ^ 2) * mean ^ 3 := by
  let P := erlangRep n hn mean hmean
  let a : ℝ := mean / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hmean_ne : mean ≠ 0 := ne_of_gt hmean
  have hrate_a : ((n : ℝ) / mean) * a = 1 := by
    dsimp [a]; field_simp
  let v1 : Fin n → ℝ := fun i => ((n - i.1 : ℕ) : ℝ) * a
  let v2 : Fin n → ℝ := fun i => ((n - i.1 : ℕ) : ℝ) * (((n - i.1 : ℕ) : ℝ) + 1) * a ^ 2
  let v3 : Fin n → ℝ := fun i =>
    ((n - i.1 : ℕ) : ℝ) * (((n - i.1 : ℕ) : ℝ) + 1) * (((n - i.1 : ℕ) : ℝ) + 2) * a ^ 3
  have hv1 : PHRep.momentVec P.T 1 = v1 := by
    apply sub_eq_zero.mp
    apply P.subgen.eq_zero_of_neg_mulVec_eq_zero
    rw [Matrix.mulVec_sub, PHRep.neg_mulVec_momentVec P.subgen 0]
    ext i
    rw [Pi.sub_apply, Pi.zero_apply, erlang_neg_mulVec_row]
    simp only [PHRep.momentVec, onesVec, Pi.smul_apply, smul_eq_mul, Nat.cast_zero, zero_add,
      one_mul]
    by_cases h : i.1 + 1 < n
    · have hcast : ((n - (i.1 + 1) : ℕ) : ℝ) = ((n - i.1 : ℕ) : ℝ) - 1 := by
        have : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]; ring
      simp only [h, dite_true, v1, hcast]
      calc
        1 - (n : ℝ) / mean * (((n - i.1 : ℕ) : ℝ) * a - (((n - i.1 : ℕ) : ℝ) - 1) * a)
            = 1 - ((n : ℝ) / mean * a) := by ring
        _ = 0 := by rw [hrate_a, sub_self]
    · have hlast : n - i.1 = 1 := by omega
      simp only [h, dite_false, v1, hlast, Nat.cast_one, one_mul, sub_zero, hrate_a, sub_self]
  have hv2 : PHRep.momentVec P.T 2 = v2 := by
    apply sub_eq_zero.mp
    apply P.subgen.eq_zero_of_neg_mulVec_eq_zero
    rw [Matrix.mulVec_sub, PHRep.neg_mulVec_momentVec P.subgen 1, hv1]
    ext i
    rw [Pi.sub_apply, Pi.zero_apply, erlang_neg_mulVec_row]
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_one]
    by_cases h : i.1 + 1 < n
    · have hcast : ((n - i.1 : ℕ) : ℝ) = ((n - (i.1 + 1) : ℕ) : ℝ) + 1 := by
        have : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      simp only [h, dite_true, v1, v2, hcast]
      set k : ℝ := ((n - (i.1 + 1) : ℕ) : ℝ)
      calc
        (1 + 1) * ((k + 1) * a) -
            (n : ℝ) / mean * ((k + 1) * (k + 1 + 1) * a ^ 2 - k * (k + 1) * a ^ 2)
            = 2 * (k + 1) * a * (1 - ((n : ℝ) / mean * a)) := by ring
        _ = 0 := by rw [hrate_a]; ring
    · have hlast : n - i.1 = 1 := by omega
      simp only [h, dite_false, v1, v2, hlast, Nat.cast_one]
      calc
        (1 + 1) * (1 * a) - (n : ℝ) / mean * (1 * (1 + 1) * a ^ 2 - 0)
            = 2 * a * (1 - ((n : ℝ) / mean * a)) := by ring
        _ = 0 := by rw [hrate_a]; ring
  have hv3 : PHRep.momentVec P.T 3 = v3 := by
    apply sub_eq_zero.mp
    apply P.subgen.eq_zero_of_neg_mulVec_eq_zero
    rw [Matrix.mulVec_sub, PHRep.neg_mulVec_momentVec P.subgen 2, hv2]
    ext i
    rw [Pi.sub_apply, Pi.zero_apply, erlang_neg_mulVec_row]
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat]
    by_cases h : i.1 + 1 < n
    · have hcast : ((n - i.1 : ℕ) : ℝ) = ((n - (i.1 + 1) : ℕ) : ℝ) + 1 := by
        have : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      simp only [h, dite_true, v2, v3, hcast]
      set k : ℝ := ((n - (i.1 + 1) : ℕ) : ℝ)
      calc
        (2 + 1) * ((k + 1) * (k + 1 + 1) * a ^ 2) -
            (n : ℝ) / mean *
              ((k + 1) * (k + 1 + 1) * (k + 1 + 2) * a ^ 3 - k * (k + 1) * (k + 2) * a ^ 3)
            = 3 * (k + 1) * (k + 2) * a ^ 2 * (1 - ((n : ℝ) / mean * a)) := by ring
        _ = 0 := by rw [hrate_a]; ring
    · have hlast : n - i.1 = 1 := by omega
      simp only [h, dite_false, v2, v3, hlast, Nat.cast_one]
      calc
        (2 + 1) * (1 * (1 + 1) * a ^ 2) -
            (n : ℝ) / mean * (1 * (1 + 1) * (1 + 2) * a ^ 3 - 0)
            = 6 * a ^ 2 * (1 - ((n : ℝ) / mean * a)) := by ring
        _ = 0 := by rw [hrate_a]; ring
  have hdot : ∀ w : Fin n → ℝ, P.α ⬝ᵥ w = w ⟨0, by omega⟩ := by
    intro w
    unfold dotProduct
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
    have hrest : ∑ x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), P.α x * w x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hne : x ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hx).1
      have hv : x.1 ≠ 0 := fun h => hne (Fin.ext h)
      simp [P, erlangRep, hv]
    rw [hrest, add_zero]
    simp [P, erlangRep]
  refine ⟨?_, ?_, ?_⟩
  · change P.α ⬝ᵥ PHRep.momentVec P.T 1 = mean
    rw [hdot, hv1]
    simp only [v1, Nat.sub_zero, a]
    field_simp
  · change P.α ⬝ᵥ PHRep.momentVec P.T 2 = ((n + 1 : ℝ) / n) * mean ^ 2
    rw [hdot, hv2]
    simp only [v2, Nat.sub_zero, a]
    field_simp
  · change P.α ⬝ᵥ PHRep.momentVec P.T 3 = (((n + 1 : ℝ) * (n + 2 : ℝ)) / (n : ℝ) ^ 2) * mean ^ 3
    rw [hdot, hv3]
    simp only [v3, Nat.sub_zero, a]
    field_simp

/-! ### Diagonal Positivity of `(-T)⁻¹` and Doob `h`-Transform Subgenerator -/

lemma IsSubgenerator.neg_inv_diag_pos {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsSubgenerator T) (j : Fin n) :
    0 < (-T)⁻¹ j j := by
  have h1 : ((-T)⁻¹ * (-T)) j j = 1 := by
    rw [Matrix.nonsing_inv_mul (-T) hT.isUnit_neg_det]
    simp
  rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at h1
  have hrest_nonpos : ∑ k ∈ Finset.univ.erase j, (-T)⁻¹ j k * (-T) k j ≤ 0 := by
    apply Finset.sum_nonpos
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hnonneg : 0 ≤ (-T)⁻¹ j k := hT.neg_inv_nonneg j k
    have hnonpos : (-T) k j ≤ 0 := by
      simp only [Matrix.neg_apply, neg_nonpos]
      exact hT.offDiag_nonneg k j hkj
    exact mul_nonpos_of_nonneg_of_nonpos hnonneg hnonpos
  have hprod_ge : 1 ≤ (-T)⁻¹ j j * (-T) j j := by linarith
  simp only [Matrix.neg_apply] at hprod_ge
  have hdiag_pos : 0 < -T j j := neg_pos.mpr (hT.diag_neg j)
  by_contra hnot
  push Not at hnot
  have : (-T)⁻¹ j j * (-T j j) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnot (le_of_lt hdiag_pos)
  linarith

lemma IsSubgenerator.tailSubgenerator {n : ℕ} {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hT : IsSubgenerator T) :
    IsSubgenerator (fun i j : Fin n => T i.succ j.succ) := by
  refine ⟨fun i => hT.diag_neg i.succ,
    fun i j hij => hT.offDiag_nonneg i.succ j.succ ((Fin.succ_injective _).ne hij), ?_, ?_⟩
  · intro i
    have hfull := hT.rowSum_nonpos i.succ
    rw [Fin.sum_univ_succ] at hfull
    have h0 : 0 ≤ T i.succ 0 := hT.offDiag_nonneg i.succ 0 (Fin.succ_ne_zero i)
    linarith
  · intro C hC
    let C' : Finset (Fin (n + 1)) := C.map ⟨Fin.succ, Fin.succ_injective _⟩
    obtain ⟨i', hi'C', hesc⟩ := hT.noClosedSubset C' hC.map
    rcases Finset.mem_map.mp hi'C' with ⟨i, hiC, rfl⟩
    dsimp at hesc
    refine ⟨i, hiC, ?_⟩
    have h0 : 0 ≤ T i.succ 0 := hT.offDiag_nonneg i.succ 0 (Fin.succ_ne_zero i)
    rcases hesc with hexit | ⟨j', hj'C', hTij'⟩
    · left
      rw [Fin.sum_univ_succ] at hexit
      linarith
    · revert hj'C' hTij'
      refine Fin.cases ?_ ?_ j'
      · intro _ hT0
        have hfull := hT.rowSum_nonpos i.succ
        rw [Fin.sum_univ_succ] at hfull
        left
        linarith
      · intro j hj'C' hTij
        have hjC : j ∉ C := by
          intro hmem
          exact hj'C' (Finset.mem_map_of_mem ⟨Fin.succ, Fin.succ_injective _⟩ hmem)
        right
        exact ⟨j, hjC, hTij⟩

/-- `h`-weighted `k`-th raw moment recursion `hMomVec T₁ h 0 = h` and
`hMomVec T₁ h (k + 1) = (k + 1) • ((-T₁)⁻¹ *ᵥ hMomVec T₁ h k)`. -/
noncomputable def hMomVec {n : ℕ} (T₁ : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) :
    ℕ → (Fin n → ℝ)
  | 0 => h
  | k + 1 => ((k + 1 : ℝ)) • ((-T₁)⁻¹ *ᵥ hMomVec T₁ h k)

lemma neg_mulVec_hMomVec {n : ℕ} {T₁ : Matrix (Fin n) (Fin n) ℝ} (hT₁ : IsSubgenerator T₁)
    (h : Fin n → ℝ) (k : ℕ) :
    (-T₁) *ᵥ hMomVec T₁ h (k + 1) = ((k + 1 : ℝ)) • hMomVec T₁ h k := by
  simp only [hMomVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (-T₁) hT₁.isUnit_neg_det]
  rw [Matrix.one_mulVec]

lemma hMomVec_add {n : ℕ} {T₁ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ h₂ : Fin n → ℝ) (k : ℕ) :
    hMomVec T₁ (h₁ + h₂) k = hMomVec T₁ h₁ k + hMomVec T₁ h₂ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [hMomVec, ih, Matrix.mulVec_add, smul_add]

lemma hMomVec_ones {n : ℕ} {T₁ : Matrix (Fin n) (Fin n) ℝ} (k : ℕ) :
    hMomVec T₁ (onesVec n) k = PHRep.momentVec T₁ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [hMomVec, PHRep.momentVec, ih]

lemma hMomVec_nonneg {n : ℕ} {T₁ : Matrix (Fin n) (Fin n) ℝ} (hT₁ : IsSubgenerator T₁)
    {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i) (k : ℕ) (i : Fin n) :
    0 ≤ hMomVec T₁ h k i := by
  induction k generalizing i with
  | zero => exact hh i
  | succ k ih =>
      simp only [hMomVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg (fun j _ => mul_nonneg (hT₁.neg_inv_nonneg i j) (ih j))

/-- If `h ≥ 0` and `(-T₁) *ᵥ h ≥ 0`, then `{j | h j = 0}` has zero transition rate into `{l | h l > 0}`. -/
lemma offDiag_zero_of_h_zero {n : ℕ} {T₁ : Matrix (Fin n) (Fin n) ℝ}
    (hT₁ : IsSubgenerator T₁) {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i)
    (hAh : ∀ i, 0 ≤ ((-T₁) *ᵥ h) i) {j l : Fin n} (hhj : h j = 0) (hhl : 0 < h l) :
    T₁ j l = 0 := by
  have hjl : j ≠ l := fun heq => by subst heq; linarith
  have hrow := hAh j
  simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply] at hrow
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hrow
  simp only [hhj, mul_zero, zero_add] at hrow
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.univ.erase j, T₁ j k * h k :=
    Finset.sum_nonneg (fun k hk =>
      mul_nonneg (hT₁.offDiag_nonneg j k (Ne.symm (Finset.mem_erase.mp hk).1)) (hh k))
  have hsum_eq : ∑ k ∈ Finset.univ.erase j, T₁ j k * h k = 0 := by
    have hneg : ∑ k ∈ Finset.univ.erase j, -T₁ j k * h k =
        -(∑ k ∈ Finset.univ.erase j, T₁ j k * h k) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hneg] at hrow
    linarith
  have hprod : T₁ j l * h l = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k hk =>
      mul_nonneg (hT₁.offDiag_nonneg j k (Ne.symm (Finset.mem_erase.mp hk).1)) (hh k))).mp
      hsum_eq l (Finset.mem_erase.mpr ⟨Ne.symm hjl, Finset.mem_univ l⟩)
  exact (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hhl)

/-- Whenever `h j = 0` (with `h ≥ 0` and `(-T₁) *ᵥ h ≥ 0`), `hMomVec T₁ h k j = 0` for all `k`. -/
lemma hMomVec_eq_zero_of_h_eq_zero {n : ℕ} {T₁ : Matrix (Fin n) (Fin n) ℝ}
    (hT₁ : IsSubgenerator T₁) {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i)
    (hAh : ∀ i, 0 ≤ ((-T₁) *ᵥ h) i) :
    ∀ (k : ℕ) {j : Fin n}, h j = 0 → hMomVec T₁ h k j = 0 := by
  intro k
  induction k with
  | zero => intro j hj; exact hj
  | succ k ih =>
      let v : Fin n → ℝ := hMomVec T₁ h (k + 1)
      let w : Fin n → ℝ := fun j => if h j = 0 then -v j else 0
      have hw_nonneg : ∀ j : Fin n, 0 ≤ w j := by
        apply hT₁.nonneg_of_neg_mulVec_nonneg
        intro i
        by_cases hhi : h i = 0
        · have h1 : ((-T₁) *ᵥ w) i = -((-T₁) *ᵥ v) i := by
            simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, w]
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro l _
            by_cases hhl : h l = 0
            · simp [hhl]
            · have hlpos : 0 < h l := lt_of_le_of_ne (hh l) (Ne.symm hhl)
              simp [hhl, offDiag_zero_of_h_zero hT₁ hh hAh hhi hlpos]
          rw [h1, show v = hMomVec T₁ h (k + 1) from rfl, neg_mulVec_hMomVec hT₁ h k]
          simp [Pi.smul_apply, ih hhi]
        · simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, w]
          apply Finset.sum_nonneg
          intro l _
          by_cases hhl : h l = 0
          · have hil : i ≠ l := fun heq => hhi (heq ▸ hhl)
            simp only [hhl, ite_true]
            have : -T₁ i l * -v l = T₁ i l * v l := by ring
            rw [this]
            exact mul_nonneg (hT₁.offDiag_nonneg i l hil) (hMomVec_nonneg hT₁ hh (k + 1) l)
          · simp [hhl]
      intro j hhj
      have h1 := hw_nonneg j
      simp only [w, hhj, ite_true] at h1
      have h2 := hMomVec_nonneg hT₁ hh (k + 1) j
      dsimp [v] at h1
      linarith

/-- If `β ⬝ᵥ h = 0` (with `β ≥ 0, h ≥ 0, (-T₁) *ᵥ h ≥ 0`), then `β ⬝ᵥ hMomVec T₁ h k = 0` for all `k`. -/
lemma dot_hMomVec_eq_zero_of_dot_zero {n : ℕ} {T₁ : Matrix (Fin n) (Fin n) ℝ}
    (hT₁ : IsSubgenerator T₁) {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i)
    (hAh : ∀ i, 0 ≤ ((-T₁) *ᵥ h) i) {β : Fin n → ℝ} (hβ : ∀ i, 0 ≤ β i)
    (h0 : β ⬝ᵥ h = 0) (k : ℕ) :
    β ⬝ᵥ hMomVec T₁ h k = 0 := by
  unfold dotProduct at h0 ⊢
  apply Finset.sum_eq_zero
  intro i _
  have hterm : β i * h i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hβ j) (hh j))).mp h0 i
      (Finset.mem_univ i)
  rcases mul_eq_zero.mp hterm with hβi | hhi
  · simp [hβi]
  · simp [hMomVec_eq_zero_of_h_eq_zero hT₁ hh hAh k hhi]

/-- If `β ⬝ᵥ hMomVec T₁ h 2 = 0`, then `β ⬝ᵥ h = 0`, `β ⬝ᵥ hMomVec T₁ h 1 = 0`, and
`β ⬝ᵥ hMomVec T₁ h 3 = 0`. -/
lemma dot_hMomVec_vanish_of_second_zero {n : ℕ} {T₁ : Matrix (Fin n) (Fin n) ℝ}
    (hT₁ : IsSubgenerator T₁) {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i)
    (hAh : ∀ i, 0 ≤ ((-T₁) *ᵥ h) i) {β : Fin n → ℝ} (hβ : ∀ i, 0 ≤ β i)
    (hu2 : β ⬝ᵥ hMomVec T₁ h 2 = 0) :
    β ⬝ᵥ h = 0 ∧ β ⬝ᵥ hMomVec T₁ h 1 = 0 ∧ β ⬝ᵥ hMomVec T₁ h 3 = 0 := by
  have hdiag_lb : ∀ (y : Fin n → ℝ), (∀ j, 0 ≤ y j) → ∀ i,
      (-T₁)⁻¹ i i * y i ≤ ((-T₁)⁻¹ *ᵥ y) i := by
    intro y hy i
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, (-T₁)⁻¹ i j * y j :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hT₁.neg_inv_nonneg i j) (hy j))
    linarith
  have hdot0 : β ⬝ᵥ h = 0 := by
    unfold dotProduct at hu2 ⊢
    apply Finset.sum_eq_zero
    intro i _
    have h2i : β i * hMomVec T₁ h 2 i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hβ j) (hMomVec_nonneg hT₁ hh 2 j))).mp hu2 i (Finset.mem_univ i)
    rcases mul_eq_zero.mp h2i with hβi | hm2i
    · simp [hβi]
    · have hlb1 := hdiag_lb (hMomVec T₁ h 1) (hMomVec_nonneg hT₁ hh 1) i
      have hm2_def : hMomVec T₁ h 2 i = 2 * ((-T₁)⁻¹ *ᵥ hMomVec T₁ h 1) i := by
        rw [hMomVec]; simp only [Pi.smul_apply, smul_eq_mul]; norm_num
      rw [hm2_def] at hm2i
      have hinv1 : ((-T₁)⁻¹ *ᵥ hMomVec T₁ h 1) i = 0 := by linarith
      have hdpos : 0 < (-T₁)⁻¹ i i := hT₁.neg_inv_diag_pos i
      have hm1_ge : 0 ≤ hMomVec T₁ h 1 i := hMomVec_nonneg hT₁ hh 1 i
      have hm1i : hMomVec T₁ h 1 i = 0 := by nlinarith
      have hlb0 := hdiag_lb h hh i
      have hm1_def : hMomVec T₁ h 1 i = ((-T₁)⁻¹ *ᵥ h) i := by
        rw [hMomVec]; simp only [hMomVec, Pi.smul_apply, smul_eq_mul]; norm_num
      rw [hm1_def] at hm1i
      have hhi_ge : 0 ≤ h i := hh i
      have hhi : h i = 0 := by nlinarith
      simp [hhi]
  exact ⟨hdot0,
    dot_hMomVec_eq_zero_of_dot_zero hT₁ hh hAh hβ hdot0 1,
    dot_hMomVec_eq_zero_of_dot_zero hT₁ hh hAh hβ hdot0 3⟩

/-- Doob `h`-transform `m`-state PH representation on `S = {i | 0 < h i}`. -/
noncomputable def doobPHRep {n m : ℕ}
    (T₁ : Matrix (Fin n) (Fin n) ℝ) (hT₁ : IsSubgenerator T₁)
    (h : Fin n → ℝ) (hh_nonneg : ∀ i, 0 ≤ h i) (hAh : ∀ i, 0 ≤ ((-T₁) *ᵥ h) i)
    (S : Finset (Fin n)) (hS : ∀ i, i ∈ S ↔ 0 < h i)
    (e : Fin m ≃ {i : Fin n // i ∈ S})
    (β : Fin n → ℝ) (hβ_nonneg : ∀ i, 0 ≤ β i)
    (q : ℝ) (hq_pos : 0 < q) (hβh_le : β ⬝ᵥ h ≤ q) : PHRep m := by
  let TD : Matrix (Fin m) (Fin m) ℝ :=
    fun a b => (h (e a).1)⁻¹ * T₁ (e a).1 (e b).1 * h (e b).1
  have hh_pos : ∀ a : Fin m, 0 < h (e a).1 := fun a => (hS (e a).1).mp (e a).2
  have hh_zero : ∀ j : Fin n, j ∉ S → h j = 0 := by
    intro j hj
    exact le_antisymm (not_lt.mp (fun hp => hj ((hS j).mpr hp))) (hh_nonneg j)
  have hsum_S : ∀ i : Fin n,
      ∑ a : Fin m, T₁ i (e a).1 * h (e a).1 = ∑ j : Fin n, T₁ i j * h j := by
    intro i
    have h1 : ∑ a : Fin m, T₁ i (e a).1 * h (e a).1 =
        ∑ x : {j : Fin n // j ∈ S}, T₁ i x.1 * h x.1 :=
      Equiv.sum_comp e (fun x => T₁ i x.1 * h x.1)
    rw [h1, Finset.univ_eq_attach, Finset.sum_attach S (fun j => T₁ i j * h j)]
    apply Finset.sum_subset (Finset.subset_univ S)
    intro j _ hjS
    rw [hh_zero j hjS, mul_zero]
  refine
    { α := fun a => (β (e a).1 * h (e a).1) / q
      T := TD
      α_nonneg := fun a =>
        div_nonneg (mul_nonneg (hβ_nonneg _) (le_of_lt (hh_pos a))) (le_of_lt hq_pos)
      α_sum_le_one := ?_
      subgen := ?_ }
  · rw [← Finset.sum_div]
    apply (div_le_one hq_pos).mpr
    have h1 : ∑ a : Fin m, β (e a).1 * h (e a).1 =
        ∑ x : {j : Fin n // j ∈ S}, β x.1 * h x.1 :=
      Equiv.sum_comp e (fun x => β x.1 * h x.1)
    rw [h1, Finset.univ_eq_attach, Finset.sum_attach S (fun j => β j * h j)]
    have h2 : ∑ j ∈ S, β j * h j = β ⬝ᵥ h := by
      unfold dotProduct
      apply Finset.sum_subset (Finset.subset_univ S)
      intro j _ hjS
      rw [hh_zero j hjS, mul_zero]
    rw [h2]
    exact hβh_le
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro a
      dsimp [TD]
      have hne : h (e a).1 ≠ 0 := ne_of_gt (hh_pos a)
      have : (h (e a).1)⁻¹ * T₁ (e a).1 (e a).1 * h (e a).1 = T₁ (e a).1 (e a).1 := by
        field_simp
      rw [this]
      exact hT₁.diag_neg _
    · intro a b hab
      dsimp [TD]
      have hne : (e a).1 ≠ (e b).1 := fun h => hab (e.injective (Subtype.ext h))
      exact mul_nonneg
        (mul_nonneg (inv_nonneg.mpr (le_of_lt (hh_pos a))) (hT₁.offDiag_nonneg _ _ hne))
        (le_of_lt (hh_pos b))
    · intro a
      dsimp [TD]
      have hfactor : ∑ b : Fin m, (h (e a).1)⁻¹ * T₁ (e a).1 (e b).1 * h (e b).1 =
          (h (e a).1)⁻¹ * ∑ b : Fin m, T₁ (e a).1 (e b).1 * h (e b).1 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _; ring
      rw [hfactor, hsum_S]
      have hrow : ∑ j : Fin n, T₁ (e a).1 j * h j = -((-T₁) *ᵥ h) (e a).1 := by
        simp [Matrix.mulVec, dotProduct]
      rw [hrow]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt (hh_pos a)))
        (neg_nonpos.mpr (hAh _))
    · intro C hC
      by_contra hclosed
      push Not at hclosed
      let emb : Fin m ↪ Fin n := ⟨fun a => (e a).1, fun a b h => e.injective (Subtype.ext h)⟩
      let C' : Finset (Fin n) := C.map emb
      let y : Fin n → ℝ := fun k => if k ∈ C' then -h k else 0
      have hy_nonneg : ∀ k : Fin n, 0 ≤ y k := by
        apply hT₁.nonneg_of_neg_mulVec_nonneg
        intro k
        by_cases hkC : k ∈ C'
        · rcases Finset.mem_map.mp hkC with ⟨a, haC, rfl⟩
          have ⟨hrow_ge, hno_esc⟩ := hclosed a haC
          have h1 : ∑ b : Fin m, TD a b =
              (h (e a).1)⁻¹ * ∑ j : Fin n, T₁ (e a).1 j * h j := by
            dsimp [TD]
            rw [← hsum_S, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b _; ring
          have h2 : ∑ j : Fin n, T₁ (e a).1 j * h j ≤ 0 := by
            have := hAh (e a).1
            simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, neg_mul,
              Finset.sum_neg_distrib, Right.nonneg_neg_iff] at this
            exact this
          have hrow_le : ∑ b : Fin m, TD a b ≤ 0 := by
            rw [h1]
            exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt (hh_pos a))) h2
          have hrow_zero : ∑ b : Fin m, TD a b = 0 := le_antisymm hrow_le hrow_ge
          have hAh_zero : ∑ j : Fin n, T₁ (e a).1 j * h j = 0 := by
            rw [h1] at hrow_zero
            exact (mul_eq_zero.mp hrow_zero).resolve_left (ne_of_gt (inv_pos.mpr (hh_pos a)))
          have hout_zero : ∀ j : Fin n, j ∉ C' → T₁ (e a).1 j * h j = 0 := by
            intro j hjC'
            by_cases hjS : j ∈ S
            · let b : Fin m := e.symm ⟨j, hjS⟩
              have hb_eq : (e b).1 = j := by simp [b]
              have hbC : b ∉ C := by
                intro hb
                apply hjC'
                change j ∈ C.map emb
                rw [← hb_eq]
                exact Finset.mem_map_of_mem emb hb
              have hle0 : TD a b ≤ 0 := hno_esc b hbC
              have hab_ne : a ≠ b := fun h => hbC (h ▸ haC)
              have hne_idx : (e a).1 ≠ (e b).1 := fun h => hab_ne (e.injective (Subtype.ext h))
              have hge0 : 0 ≤ TD a b :=
                mul_nonneg
                  (mul_nonneg (inv_nonneg.mpr (le_of_lt (hh_pos a)))
                    (hT₁.offDiag_nonneg _ _ hne_idx))
                  (le_of_lt (hh_pos b))
              have hTD0 : TD a b = 0 := le_antisymm hle0 hge0
              dsimp [TD] at hTD0
              rw [hb_eq] at hTD0
              have : (h (e a).1)⁻¹ * (T₁ (e a).1 j * h j) = 0 := by
                rw [← hTD0]; ring
              exact (mul_eq_zero.mp this).resolve_left (ne_of_gt (inv_pos.mpr (hh_pos a)))
            · rw [hh_zero j hjS, mul_zero]
          have hval : ((-T₁) *ᵥ y) (emb a) = ∑ j : Fin n, T₁ (e a).1 j * h j := by
            have hemb : emb a = (e a).1 := rfl
            rw [hemb]
            simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, y]
            apply Finset.sum_congr rfl
            intro j _
            by_cases hj : j ∈ C'
            · simp [hj]
            · simp [hj, hout_zero j hj]
          rw [hval, hAh_zero]
        · simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, y]
          apply Finset.sum_nonneg
          intro j _
          by_cases hj : j ∈ C'
          · simp only [hj, ite_true]
            have hkj : k ≠ j := fun h => hkC (h ▸ hj)
            have : -T₁ k j * -h j = T₁ k j * h j := by ring
            rw [this]
            exact mul_nonneg (hT₁.offDiag_nonneg k j hkj) (hh_nonneg j)
          · simp [hj]
      rcases hC with ⟨a₀, ha₀C⟩
      have ha₀C' : (e a₀).1 ∈ C' := Finset.mem_map_of_mem emb ha₀C
      have h1 := hy_nonneg (e a₀).1
      simp only [y, ha₀C', ite_true] at h1
      linarith [hh_pos a₀]

lemma doobPHRep_rawMoment_succ {n m : ℕ}
    (T₁ : Matrix (Fin n) (Fin n) ℝ) (hT₁ : IsSubgenerator T₁)
    (h : Fin n → ℝ) (hh_nonneg : ∀ i, 0 ≤ h i) (hAh : ∀ i, 0 ≤ ((-T₁) *ᵥ h) i)
    (S : Finset (Fin n)) (hS : ∀ i, i ∈ S ↔ 0 < h i)
    (e : Fin m ≃ {i : Fin n // i ∈ S})
    (β : Fin n → ℝ) (hβ_nonneg : ∀ i, 0 ≤ β i)
    (q : ℝ) (hq_pos : 0 < q) (hβh_le : β ⬝ᵥ h ≤ q) (k : ℕ) :
    (doobPHRep T₁ hT₁ h hh_nonneg hAh S hS e β hβ_nonneg q hq_pos hβh_le).rawMoment (k + 1) =
      (β ⬝ᵥ hMomVec T₁ h (k + 1)) / q := by
  classical
  let PD := doobPHRep T₁ hT₁ h hh_nonneg hAh S hS e β hβ_nonneg q hq_pos hβh_le
  have hh_zero : ∀ j : Fin n, j ∉ S → h j = 0 := by
    intro j hj
    exact le_antisymm (not_lt.mp (fun hp => hj ((hS j).mpr hp))) (hh_nonneg j)
  let w : ℕ → Fin n → ℝ := fun r i =>
    if hi : i ∈ S then h i * PHRep.momentVec PD.T r (e.symm ⟨i, hi⟩) else 0
  have hw_eq : ∀ r : ℕ, hMomVec T₁ h r = w r := by
    intro r
    induction r with
    | zero =>
        ext i
        by_cases hi : i ∈ S
        · simp [hMomVec, w, hi, PHRep.momentVec, onesVec]
        · simp [hMomVec, w, hi, hh_zero i hi]
    | succ r ihr =>
        apply sub_eq_zero.mp
        apply hT₁.eq_zero_of_neg_mulVec_eq_zero
        rw [Matrix.mulVec_sub, neg_mulVec_hMomVec hT₁ h r, ihr]
        ext i
        rw [Pi.sub_apply, Pi.zero_apply]
        by_cases hi : i ∈ S
        · let a : Fin m := e.symm ⟨i, hi⟩
          have ha_val : (e a).1 = i := by simp [a]
          have hhi_pos : 0 < h i := (hS i).mp hi
          have hhi_ne : h i ≠ 0 := ne_of_gt hhi_pos
          have hPD_row := congrFun (PHRep.neg_mulVec_momentVec PD.subgen r) a
          simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Pi.smul_apply, smul_eq_mul]
            at hPD_row ⊢
          have hsum_eq : ∑ j : Fin n, -T₁ i j * w (r + 1) j =
              h i * ∑ b : Fin m, -PD.T a b * PHRep.momentVec PD.T (r + 1) b := by
            have h1 : ∑ j : Fin n, -T₁ i j * w (r + 1) j =
                ∑ j ∈ S, -T₁ i j * w (r + 1) j := by
              symm
              apply Finset.sum_subset (Finset.subset_univ S)
              intro j _ hjS
              simp [w, hjS]
            rw [h1, ← Finset.sum_attach S, ← Finset.univ_eq_attach, ← Equiv.sum_comp e,
              Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _
            have hbS : (e b).1 ∈ S := (e b).2
            have hesymm : e.symm ⟨(e b).1, hbS⟩ = b := e.symm_apply_apply b
            simp only [w, hbS, dite_true, hesymm, PD, doobPHRep, ha_val]
            field_simp
          rw [hsum_eq, hPD_row]
          simp only [w, hi, dite_true, a]
          ring
        · have hhi0 : h i = 0 := hh_zero i hi
          simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Pi.smul_apply, smul_eq_mul,
            w, hi, dite_false, mul_zero]
          have hsum0 : ∑ j : Fin n, -T₁ i j *
              (if hj : j ∈ S then h j * PHRep.momentVec PD.T (r + 1) (e.symm ⟨j, hj⟩) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro j _
            by_cases hj : j ∈ S
            · have hj_pos : 0 < h j := (hS j).mp hj
              simp [hj, offDiag_zero_of_h_zero hT₁ hh_nonneg hAh hhi0 hj_pos]
            · simp [hj]
          linarith
  rw [hw_eq (k + 1)]
  change (∑ b : Fin m, ((β (e b).1 * h (e b).1) / q) * PHRep.momentVec PD.T (k + 1) b) =
    (∑ j : Fin n, β j * w (k + 1) j) / q
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  have h1 : ∑ j : Fin n, β j * w (k + 1) j = ∑ j ∈ S, β j * w (k + 1) j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro j _ hjS
    simp [w, hjS]
  rw [h1, ← Finset.sum_attach S, ← Finset.univ_eq_attach, ← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro b _
  have hbS : (e b).1 ∈ S := (e b).2
  have hesymm : e.symm ⟨(e b).1, hbS⟩ = b := e.symm_apply_apply b
  simp only [w, hbS, dite_true, hesymm, PD]
  field_simp

/-! ### Main Induction Helpers: Doob Sub-Representation Bounds and Schur Algebra -/

private lemma coeff_b_anti {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ((n + 1 : ℝ) / n) ≤ ((m + 1 : ℝ) / m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hle : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  rw [div_le_div_iff₀ hn_pos hm_pos]
  nlinarith

private lemma coeff_c_anti {m n : ℕ} (hmn : m ≤ n) :
    ((n + 2 : ℝ) / (n + 1)) ≤ ((m + 2 : ℝ) / (m + 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  rw [div_le_div_iff₀ hn_pos hm_pos]
  nlinarith

private def PHBoundsAt (N : ℕ) : Prop :=
  ∀ (P : PHRep N), 0 < P.m1 →
    (((N + 1 : ℝ) / N) * P.m1 ^ 2 ≤ P.m2) ∧
    (((N + 2 : ℝ) / (N + 1)) * P.m2 ^ 2 ≤ P.m1 * P.m3) ∧
    (P.m2 = ((N + 1 : ℝ) / N) * P.m1 ^ 2 →
      P.IsAtomFree ∧ P.m3 = (((N + 1 : ℝ) * (N + 2 : ℝ)) / (N : ℝ) ^ 2) * P.m1 ^ 3) ∧
    (P.m1 * P.m3 = ((N + 2 : ℝ) / (N + 1)) * P.m2 ^ 2 →
      ∃ (s L : ℝ), 0 < s ∧ s ≤ 1 ∧ 0 < L ∧ (P.IsAtomFree → s = 1) ∧
        P.m1 = s * L ∧
        P.m2 = s * (((N + 1 : ℝ) / N) * L ^ 2) ∧
        P.m3 = s * ((((N + 1 : ℝ) * (N + 2 : ℝ)) / (N : ℝ) ^ 2) * L ^ 3))

private lemma dot_hMomVec_vanish_of_first_zero {n : ℕ} {T₁ : Matrix (Fin n) (Fin n) ℝ}
    (hT₁ : IsSubgenerator T₁) {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hAf : ∀ i, 0 ≤ ((-T₁) *ᵥ f) i) {β : Fin n → ℝ} (hβ : ∀ i, 0 ≤ β i)
    (h1 : β ⬝ᵥ hMomVec T₁ f 1 = 0) :
    β ⬝ᵥ f = 0 ∧ β ⬝ᵥ hMomVec T₁ f 2 = 0 ∧ β ⬝ᵥ hMomVec T₁ f 3 = 0 := by
  have h0 : β ⬝ᵥ f = 0 := by
    unfold dotProduct at h1 ⊢
    apply Finset.sum_eq_zero
    intro i _
    have hi : β i * hMomVec T₁ f 1 i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hβ j) (hMomVec_nonneg hT₁ hf 1 j))).mp h1 i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hβi | hm1i
    · simp [hβi]
    · have hlb : (-T₁)⁻¹ i i * f i ≤ ((-T₁)⁻¹ *ᵥ f) i := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, (-T₁)⁻¹ i j * f j :=
          Finset.sum_nonneg (fun j _ => mul_nonneg (hT₁.neg_inv_nonneg i j) (hf j))
        linarith
      have hm1_def : hMomVec T₁ f 1 i = ((-T₁)⁻¹ *ᵥ f) i := by
        rw [hMomVec]; simp only [hMomVec, Pi.smul_apply, smul_eq_mul]; norm_num
      rw [hm1_def] at hm1i
      have hdpos : 0 < (-T₁)⁻¹ i i := hT₁.neg_inv_diag_pos i
      have hfi_ge : 0 ≤ f i := hf i
      have hfi : f i = 0 := by nlinarith
      simp [hfi]
  exact ⟨h0,
    dot_hMomVec_eq_zero_of_dot_zero hT₁ hf hAf hβ h0 2,
    dot_hMomVec_eq_zero_of_dot_zero hT₁ hf hAf hβ h0 3⟩

private lemma doob_sub_bounds {n : ℕ} (hn : 1 ≤ n)
    (ih : ∀ m, 1 ≤ m → m ≤ n → PHBoundsAt m)
    (T₁ : Matrix (Fin n) (Fin n) ℝ) (hT₁ : IsSubgenerator T₁)
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) (hAf : ∀ i, 0 ≤ ((-T₁) *ᵥ f) i)
    (β : Fin n → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (q : ℝ) (hq : 0 < q) (hβf : β ⬝ᵥ f ≤ q) :
    let w1 := (β ⬝ᵥ hMomVec T₁ f 1) / q
    let w2 := (β ⬝ᵥ hMomVec T₁ f 2) / q
    let w3 := (β ⬝ᵥ hMomVec T₁ f 3) / q
    (w1 = 0 → w2 = 0 ∧ w3 = 0) ∧
    (((n + 1 : ℝ) / n) * w1 ^ 2 ≤ w2) ∧
    (((n + 2 : ℝ) / (n + 1)) * w2 ^ 2 ≤ w1 * w3) ∧
    (0 < w1 → w2 = ((n + 1 : ℝ) / n) * w1 ^ 2 →
      w3 = (((n + 1 : ℝ) * (n + 2 : ℝ)) / (n : ℝ) ^ 2) * w1 ^ 3) := by
  have hw1_num_nonneg : 0 ≤ β ⬝ᵥ hMomVec T₁ f 1 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hβ i) (hMomVec_nonneg hT₁ hf 1 i))
  by_cases hw1_num0 : β ⬝ᵥ hMomVec T₁ f 1 = 0
  · obtain ⟨_, hw2_0, hw3_0⟩ := dot_hMomVec_vanish_of_first_zero hT₁ hf hAf hβ hw1_num0
    dsimp only
    rw [hw1_num0, hw2_0, hw3_0]
    simp
  · have hw1_num_pos : 0 < β ⬝ᵥ hMomVec T₁ f 1 :=
      lt_of_le_of_ne hw1_num_nonneg (Ne.symm hw1_num0)
    have hw1_pos : 0 < (β ⬝ᵥ hMomVec T₁ f 1) / q := div_pos hw1_num_pos hq
    classical
    let Sf : Finset (Fin n) := Finset.univ.filter (fun i => 0 < f i)
    have hSf : ∀ i, i ∈ Sf ↔ 0 < f i := fun i => by simp [Sf]
    have hSf_ne : Sf.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ i, f i = 0 := by
        intro i
        by_contra hnz
        have hp_i : 0 < f i := lt_of_le_of_ne (hf i) (Ne.symm hnz)
        have : i ∈ Sf := (hSf i).mpr hp_i
        rw [hempty] at this
        exact Finset.notMem_empty i this
      have h0 : β ⬝ᵥ f = 0 := by simp [dotProduct, hall0]
      have : β ⬝ᵥ hMomVec T₁ f 1 = 0 :=
        dot_hMomVec_eq_zero_of_dot_zero hT₁ hf hAf hβ h0 1
      linarith
    let mf : ℕ := Sf.card
    have hmf_pos : 1 ≤ mf := Finset.card_pos.mpr hSf_ne
    have hmf_le : mf ≤ n := by
      calc
        Sf.card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = n := Fintype.card_fin n
    let ef : Fin mf ≃ {i : Fin n // i ∈ Sf} :=
      (Fintype.equivFinOfCardEq (by simp [mf])).symm
    let PD := doobPHRep T₁ hT₁ f hf hAf Sf hSf ef β hβ q hq hβf
    have hPD1 : PD.m1 = (β ⬝ᵥ hMomVec T₁ f 1) / q :=
      doobPHRep_rawMoment_succ T₁ hT₁ f hf hAf Sf hSf ef β hβ q hq hβf 0
    have hPD2 : PD.m2 = (β ⬝ᵥ hMomVec T₁ f 2) / q :=
      doobPHRep_rawMoment_succ T₁ hT₁ f hf hAf Sf hSf ef β hβ q hq hβf 1
    have hPD3 : PD.m3 = (β ⬝ᵥ hMomVec T₁ f 3) / q :=
      doobPHRep_rawMoment_succ T₁ hT₁ f hf hAf Sf hSf ef β hβ q hq hβf 2
    have hPD_pos : 0 < PD.m1 := by rw [hPD1]; exact hw1_pos
    obtain ⟨ih_var, ih_rat, ih_eq_var, _⟩ := ih mf hmf_pos hmf_le PD hPD_pos
    dsimp only
    refine ⟨fun h0 => absurd h0 (ne_of_gt hw1_pos), ?_, ?_, ?_⟩
    · rw [hPD1, hPD2] at ih_var
      exact le_trans (mul_le_mul_of_nonneg_right (coeff_b_anti hmf_pos hmf_le) (sq_nonneg _)) ih_var
    · rw [hPD1, hPD2, hPD3] at ih_rat
      exact le_trans (mul_le_mul_of_nonneg_right (coeff_c_anti hmf_le) (sq_nonneg _)) ih_rat
    · intro _ hweq
      have hmf_eq_n : mf = n := by
        by_contra hne
        have hlt : mf < n := lt_of_le_of_ne hmf_le hne
        have hm_pos : (0 : ℝ) < mf := Nat.cast_pos.mpr (by omega)
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hb_strict : ((n + 1 : ℝ) / n) < ((mf + 1 : ℝ) / mf) := by
          have hlt_r : (mf : ℝ) < n := Nat.cast_lt.mpr hlt
          rw [div_lt_div_iff₀ hn_pos hm_pos]
          nlinarith
        rw [hPD1, hPD2] at ih_var
        have : ((n + 1 : ℝ) / n) * ((β ⬝ᵥ hMomVec T₁ f 1) / q) ^ 2 <
            (β ⬝ᵥ hMomVec T₁ f 2) / q :=
          lt_of_lt_of_le (mul_lt_mul_of_pos_right hb_strict (sq_pos_of_pos hw1_pos)) ih_var
        linarith
      have hPD_eq : PD.m2 = ((mf + 1 : ℝ) / mf) * PD.m1 ^ 2 := by
        rw [hPD1, hPD2, hmf_eq_n]; exact hweq
      have h3 := (ih_eq_var hPD_eq).2
      rw [hPD1, hPD3, hmf_eq_n] at h3
      exact h3

private lemma algebraic_schur_step (n : ℕ) (hn : 1 ≤ n)
    (d w u B U3 V3 m2 m3 : ℝ)
    (hd_pos : 0 < d) (hw_nonneg : 0 ≤ w) (hdw : d + w = 1)
    (hu_nonneg : 0 ≤ u) (_hU3_nonneg : 0 ≤ U3)
    (hm2_decomp : m2 = 2 * d + u + B)
    (hm3_decomp : m3 = 3 * d * m2 + 3 * u + U3 + V3)
    (hdU3 : ((n + 2 : ℝ) / (n + 1)) * u ^ 2 ≤ d * U3)
    (hu0_U3 : u = 0 → U3 = 0)
    (hw0_BV3 : w = 0 → B = 0 ∧ V3 = 0)
    (hB_lb : ((n + 1 : ℝ) / n) * w ^ 2 ≤ B)
    (hwV3 : ((n + 2 : ℝ) / (n + 1)) * B ^ 2 ≤ w * V3)
    (hB_eq_V3 : 0 < w → B = ((n + 1 : ℝ) / n) * w ^ 2 →
      V3 = (((n + 1 : ℝ) * (n + 2 : ℝ)) / (n : ℝ) ^ 2) * w ^ 3) :
    ((((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) ≤ m2) ∧
    (((((n + 1 : ℕ) : ℝ) + 2) / (((n + 1 : ℕ) : ℝ) + 1)) * m2 ^ 2 ≤ m3) ∧
    ((m2 = (((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) ∨
      m3 = ((((n + 1 : ℕ) : ℝ) + 2) / (((n + 1 : ℕ) : ℝ) + 1)) * m2 ^ 2) →
      m2 = (((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) ∧
      m3 = ((((n + 1 : ℕ) : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) + 2)) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := ne_of_gt hn1_pos
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := ne_of_gt hn2_pos
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  rcases eq_or_lt_of_le hw_nonneg with hw0_symm | hw_pos
  · have hw0 : w = 0 := hw0_symm.symm
    obtain ⟨hB0, hV30⟩ := hw0_BV3 hw0
    have hd1 : d = 1 := by linarith
    have hm2_strict : (((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) < m2 := by
      rw [hm2_decomp, hd1, hB0]
      push_cast
      rw [div_lt_iff₀ hn1_pos]
      nlinarith
    have hm3_strict : ((((n + 1 : ℕ) : ℝ) + 2) / (((n + 1 : ℕ) : ℝ) + 1)) * m2 ^ 2 < m3 := by
      rw [hm3_decomp, hd1, hV30, hm2_decomp, hd1, hB0]
      rw [hd1, one_mul] at hdU3
      push_cast
      have h1 : 6 + 6 * u + ((n + 2 : ℝ) / (n + 1)) * u ^ 2 ≤
          3 * 1 * (2 * 1 + u + 0) + 3 * u + U3 + 0 := by linarith
      suffices h2 : ((n + 1 + 2 : ℝ) / (n + 1 + 1)) * (2 * 1 + u + 0) ^ 2 <
          6 + 6 * u + ((n + 2 : ℝ) / (n + 1)) * u ^ 2 by
        exact lt_of_lt_of_le h2 h1
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) + 1 + 1)]
      have h3 : (6 + 6 * u + ((n + 2 : ℝ) / (n + 1)) * u ^ 2) * ((n : ℝ) + 1 + 1) -
          ((n : ℝ) + 1 + 2) * (2 * 1 + u + 0) ^ 2 =
          (2 * (n : ℝ) * (n + 1) + 2 * (n : ℝ) * (n + 1) * u + u ^ 2) / (n + 1) := by
        field_simp; ring
      have hpos_num : 0 < (2 * (n : ℝ) * (n + 1) + 2 * (n : ℝ) * (n + 1) * u + u ^ 2) /
          (n + 1) := by
        apply div_pos _ hn1_pos
        have hnn : 0 < (n : ℝ) * ((n : ℝ) + 1) := mul_pos hn_pos hn1_pos
        have hnu : 0 ≤ (n : ℝ) * ((n : ℝ) + 1) * u :=
          mul_nonneg (le_of_lt hnn) hu_nonneg
        have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
        linarith
      linarith
    refine ⟨le_of_lt hm2_strict, le_of_lt hm3_strict, ?_⟩
    intro hor
    rcases hor with he2 | he3 <;> linarith
  · let M0 : ℝ := 2 * d + ((n + 1 : ℝ) / n) * w ^ 2
    have hM0_le_m2 : M0 ≤ m2 := by rw [hm2_decomp]; dsimp [M0]; linarith
    have hM0_sq : M0 - ((n + 2 : ℝ) / (n + 1)) =
        ((n + 1 : ℝ) / n) * (w - (n : ℝ) / (n + 1)) ^ 2 := by
      have hd_sub : d = 1 - w := by linarith
      dsimp [M0]
      rw [hd_sub]
      field_simp
      ring
    have hM0_ge : ((n + 2 : ℝ) / (n + 1)) ≤ M0 := by
      have hnonneg : 0 ≤ ((n + 1 : ℝ) / n) * (w - (n : ℝ) / (n + 1)) ^ 2 :=
        mul_nonneg (div_nonneg (by linarith) (le_of_lt hn_pos)) (sq_nonneg _)
      linarith
    have hM0_pos : 0 < M0 := lt_of_lt_of_le (div_pos hn2_pos hn1_pos) hM0_ge
    have hvar_N : (((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) ≤ m2 := by
      push_cast
      have hcast : ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) = ((n : ℝ) + 2) / ((n : ℝ) + 1) := by ring
      rw [hcast]
      exact le_trans hM0_ge hM0_le_m2
    have hcauchy : (m2 - d) ^ 2 - 2 * u - d ≤ u ^ 2 / d + B ^ 2 / w := by
      have hsum_udB : m2 - d = u + d + B := by linarith
      rw [hsum_udB]
      have hd_ne : d ≠ 0 := ne_of_gt hd_pos
      have hw_ne : w ≠ 0 := ne_of_gt hw_pos
      have hdiff : (u ^ 2 / d + B ^ 2 / w) - ((u + d + B) ^ 2 - 2 * u - d) =
          (w * (u + d) - d * B) ^ 2 / (d * w) := by
        have hd_sub : d = 1 - w := by linarith
        field_simp
        rw [hd_sub]
        ring
      have hge : 0 ≤ (w * (u + d) - d * B) ^ 2 / (d * w) :=
        div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hd_pos) (le_of_lt hw_pos))
      linarith
    have hU3V3 : ((n + 2 : ℝ) / (n + 1)) * ((m2 - d) ^ 2 - 2 * u - d) ≤ U3 + V3 := by
      have h1 : ((n + 2 : ℝ) / (n + 1)) * (u ^ 2 / d) ≤ U3 := by
        rw [mul_div_assoc']
        exact (div_le_iff₀ hd_pos).mpr (by rw [mul_comm U3 d]; exact hdU3)
      have h2 : ((n + 2 : ℝ) / (n + 1)) * (B ^ 2 / w) ≤ V3 := by
        rw [mul_div_assoc']
        exact (div_le_iff₀ hw_pos).mpr (by rw [mul_comm V3 w]; exact hwV3)
      have hc_nonneg : 0 ≤ ((n + 2 : ℝ) / (n + 1)) := div_nonneg (le_of_lt hn2_pos) (le_of_lt hn1_pos)
      calc
        ((n + 2 : ℝ) / (n + 1)) * ((m2 - d) ^ 2 - 2 * u - d)
            ≤ ((n + 2 : ℝ) / (n + 1)) * (u ^ 2 / d + B ^ 2 / w) :=
              mul_le_mul_of_nonneg_left hcauchy hc_nonneg
        _ = ((n + 2 : ℝ) / (n + 1)) * (u ^ 2 / d) + ((n + 2 : ℝ) / (n + 1)) * (B ^ 2 / w) :=
              mul_add _ _ _
        _ ≤ U3 + V3 := add_le_add h1 h2
    let F : ℝ → ℝ → ℝ := fun m u_val =>
      m ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) +
        (((n : ℝ) - 1) / ((n : ℝ) + 1)) * (d * m + u_val) -
        (((n : ℝ) + 2) / ((n : ℝ) + 1)) * d * w
    have hm3_sub_ge_F : F m2 u ≤ m3 - (((n : ℝ) + 3) / ((n : ℝ) + 2)) * m2 ^ 2 := by
      have halg : 3 * d * m2 + 3 * u +
          ((n + 2 : ℝ) / (n + 1)) * ((m2 - d) ^ 2 - 2 * u - d) -
          (((n : ℝ) + 3) / ((n : ℝ) + 2)) * m2 ^ 2 = F m2 u := by
        have hd_sub : d = 1 - w := by linarith
        dsimp [F]
        field_simp
        rw [hd_sub]
        ring
      rw [hm3_decomp, ← halg]
      linarith
    have hF_mono : F M0 0 ≤ F m2 u := by
      dsimp [F]
      have hm2_sq : M0 ^ 2 ≤ m2 ^ 2 := pow_le_pow_left₀ (le_of_lt hM0_pos) hM0_le_m2 2
      have h1 : M0 ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤
          m2 ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) :=
        div_le_div_of_nonneg_right hm2_sq (mul_nonneg (le_of_lt hn1_pos) (le_of_lt hn2_pos))
      have hcoeff_nonneg : 0 ≤ ((n : ℝ) - 1) / ((n : ℝ) + 1) :=
        div_nonneg (by linarith) (le_of_lt hn1_pos)
      have h2 : d * M0 + 0 ≤ d * m2 + u :=
        add_le_add (mul_le_mul_of_nonneg_left hM0_le_m2 (le_of_lt hd_pos)) hu_nonneg
      have h3 : (((n : ℝ) - 1) / ((n : ℝ) + 1)) * (d * M0 + 0) ≤
          (((n : ℝ) - 1) / ((n : ℝ) + 1)) * (d * m2 + u) :=
        mul_le_mul_of_nonneg_left h2 hcoeff_nonneg
      linarith
    have hFM0_factor : F M0 0 =
        ((((n : ℝ) + 1) * w - n) ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          (w ^ 2 / (n : ℝ) ^ 2 - w + (2 * ((n : ℝ) + 1)) / n) := by
      have hd_sub : d = 1 - w := by linarith
      dsimp [F, M0]
      rw [hd_sub]
      field_simp
      ring
    have hquad_pos : 0 < w ^ 2 / (n : ℝ) ^ 2 - w + (2 * ((n : ℝ) + 1)) / n := by
      have hw_lt1 : w < 1 := by linarith
      have h2n : 2 < (2 * ((n : ℝ) + 1)) / n := by
        rw [lt_div_iff₀ hn_pos]
        linarith
      have hsq : 0 ≤ w ^ 2 / (n : ℝ) ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    have hFM0_nonneg : 0 ≤ F M0 0 := by
      rw [hFM0_factor]
      exact mul_nonneg
        (div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hn1_pos) (le_of_lt hn2_pos)))
        (le_of_lt hquad_pos)
    have hrat_N : ((((n + 1 : ℕ) : ℝ) + 2) / (((n + 1 : ℕ) : ℝ) + 1)) * m2 ^ 2 ≤ m3 := by
      push_cast
      have hcast : ((n : ℝ) + 1 + 2) / ((n : ℝ) + 1 + 1) =
          ((n : ℝ) + 3) / ((n : ℝ) + 2) := by ring
      rw [hcast]
      linarith
    refine ⟨hvar_N, hrat_N, ?_⟩
    intro hor
    have hm2_eq_b : m2 = (((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) := by
      rcases hor with he2 | he3
      · exact he2
      · push_cast at he3 ⊢
        have hcast3 : ((n : ℝ) + 1 + 2) / ((n : ℝ) + 1 + 1) =
            ((n : ℝ) + 3) / ((n : ℝ) + 2) := by ring
        rw [hcast3] at he3
        have hFM0_eq0 : F M0 0 = 0 := le_antisymm (by linarith) hFM0_nonneg
        have hF_eq : F m2 u = F M0 0 := le_antisymm (by linarith) hF_mono
        have hm2_eq_M0 : m2 = M0 := by
          by_contra hne
          have hlt : M0 < m2 := lt_of_le_of_ne hM0_le_m2 (Ne.symm hne)
          have hsq_lt : M0 ^ 2 < m2 ^ 2 := pow_lt_pow_left₀ hlt (le_of_lt hM0_pos) (by decide)
          have h1 : M0 ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) <
              m2 ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) :=
            div_lt_div_of_pos_right hsq_lt (mul_pos hn1_pos hn2_pos)
          have hcoeff_nonneg : 0 ≤ ((n : ℝ) - 1) / ((n : ℝ) + 1) :=
            div_nonneg (by linarith) (le_of_lt hn1_pos)
          have h2 : (((n : ℝ) - 1) / ((n : ℝ) + 1)) * (d * M0 + 0) ≤
              (((n : ℝ) - 1) / ((n : ℝ) + 1)) * (d * m2 + u) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hM0_le_m2 (le_of_lt hd_pos)) hu_nonneg)
              hcoeff_nonneg
          dsimp [F] at hF_eq
          linarith
        rw [hFM0_factor] at hFM0_eq0
        have hsq0 : ((((n : ℝ) + 1) * w - n) ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) = 0 :=
          (mul_eq_zero.mp hFM0_eq0).resolve_right (ne_of_gt hquad_pos)
        have hwn : ((n : ℝ) + 1) * w - n = 0 := by
          have hnum : (((n : ℝ) + 1) * w - n) ^ 2 = 0 :=
            (div_eq_zero_iff.mp hsq0).resolve_right (ne_of_gt (mul_pos hn1_pos hn2_pos))
          exact sq_eq_zero_iff.mp hnum
        have hw_val : w = (n : ℝ) / ((n : ℝ) + 1) := by
          apply eq_div_of_mul_eq hn1_ne
          linarith
        rw [hm2_eq_M0]
        have : M0 = ((n + 2 : ℝ) / (n + 1)) := by
          have := hM0_sq
          rw [hw_val, sub_self] at this
          linarith
        rw [this]; ring
    have hm2_nice : m2 = ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
      rw [hm2_eq_b]; push_cast; ring
    have hM0_eq : M0 = ((n : ℝ) + 2) / ((n : ℝ) + 1) := le_antisymm (by linarith) hM0_ge
    have hw_val : w = (n : ℝ) / ((n : ℝ) + 1) := by
      have h0 : ((n + 1 : ℝ) / n) * (w - (n : ℝ) / (n + 1)) ^ 2 = 0 := by linarith
      have hb_ne : ((n + 1 : ℝ) / n) ≠ 0 := ne_of_gt (div_pos hn1_pos hn_pos)
      have hsq : (w - (n : ℝ) / (n + 1)) ^ 2 = 0 :=
        (mul_eq_zero.mp h0).resolve_left hb_ne
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hd_val : d = 1 / ((n : ℝ) + 1) := by
      have : d = 1 - w := by linarith
      rw [this, hw_val]; field_simp; ring
    have hu_plus_B : u + (B - ((n + 1 : ℝ) / n) * w ^ 2) = 0 := by
      have : m2 = M0 + u + (B - ((n + 1 : ℝ) / n) * w ^ 2) := by
        rw [hm2_decomp]; dsimp [M0]; ring
      linarith
    have hu_eq0 : u = 0 := le_antisymm (by linarith) hu_nonneg
    have hB_eq : B = ((n + 1 : ℝ) / n) * w ^ 2 := by linarith
    have hU3_eq0 : U3 = 0 := hu0_U3 hu_eq0
    have hV3_eq : V3 = (((n + 1 : ℝ) * (n + 2 : ℝ)) / (n : ℝ) ^ 2) * w ^ 3 :=
      hB_eq_V3 hw_pos hB_eq
    refine ⟨hm2_eq_b, ?_⟩
    rw [hm3_decomp, hd_val, hm2_nice, hu_eq0, hU3_eq0, hV3_eq, hw_val]
    push_cast
    field_simp
    ring

private lemma unit_mean_state_zero_bounds {N : ℕ} (hN : 1 ≤ N)
    (ih : ∀ m < N, 1 ≤ m → PHBoundsAt m)
    (S : Matrix (Fin N) (Fin N) ℝ) (hS_sub : IsSubgenerator S)
    (hM1 : PHRep.momentVec S 1 ⟨0, by omega⟩ = 1) :
    let m2 := PHRep.momentVec S 2 ⟨0, by omega⟩
    let m3 := PHRep.momentVec S 3 ⟨0, by omega⟩
    ((N + 1 : ℝ) / N ≤ m2) ∧
    (((N + 2 : ℝ) / (N + 1)) * m2 ^ 2 ≤ m3) ∧
    ((m2 = (N + 1 : ℝ) / N ∨ m3 = ((N + 2 : ℝ) / (N + 1)) * m2 ^ 2) →
      m2 = (N + 1 : ℝ) / N ∧
      m3 = (((N + 1 : ℝ) * (N + 2 : ℝ)) / (N : ℝ) ^ 2)) := by
  rcases eq_or_lt_of_le hN with rfl | hN_gt1
  · have hz0 : (⟨0, by omega⟩ : Fin 1) = 0 := Subsingleton.elim _ _
    dsimp only
    rw [hz0] at hM1 ⊢
    have hm0 : PHRep.momentVec S 0 0 = 1 := rfl
    have hr0 := congrFun (PHRep.neg_mulVec_momentVec hS_sub 0) 0
    have hr1 := congrFun (PHRep.neg_mulVec_momentVec hS_sub 1) 0
    have hr2 := congrFun (PHRep.neg_mulVec_momentVec hS_sub 2) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.neg_apply,
      Pi.smul_apply, smul_eq_mul] at hr0 hr1 hr2
    have h1 : PHRep.momentVec S (0 + 1) 0 = 1 := hM1
    rw [h1, hm0] at hr0
    have hS00 : -S 0 0 = 1 := by norm_num at hr0; linarith
    have hm2_0 : PHRep.momentVec S 2 0 = 2 := by
      change PHRep.momentVec S (1 + 1) 0 = 2
      rw [hS00, hM1] at hr1
      norm_num at hr1
      linarith
    have hm3_0 : PHRep.momentVec S 3 0 = 6 := by
      change PHRep.momentVec S (2 + 1) 0 = 6
      rw [hS00, hm2_0] at hr2
      norm_num at hr2
      linarith
    rw [hm2_0, hm3_0]
    norm_num
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 1 := ⟨N - 1, by omega⟩
    have hn1 : 1 ≤ n := by omega
    have hz0 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
    dsimp only
    rw [hz0] at hM1 ⊢
    set m2 : ℝ := PHRep.momentVec S 2 0 with hm2_def
    set m3 : ℝ := PHRep.momentVec S 3 0 with hm3_def
    let lam0 : ℝ := -S 0 0
    have hlam0_pos : 0 < lam0 := neg_pos.mpr (hS_sub.diag_neg 0)
    let a : ℝ := lam0⁻¹
    have ha_pos : 0 < a := inv_pos.mpr hlam0_pos
    have hlam_a : lam0 * a = 1 := mul_inv_cancel₀ (ne_of_gt hlam0_pos)
    let β : Fin n → ℝ := fun i => a * S 0 i.succ
    have hβ_nonneg : ∀ i, 0 ≤ β i := fun i =>
      mul_nonneg (le_of_lt ha_pos) (hS_sub.offDiag_nonneg 0 i.succ (Fin.succ_ne_zero i).symm)
    have hβ_sum_le : ∑ i : Fin n, β i ≤ 1 := by
      have hrow0 := hS_sub.rowSum_nonpos 0
      rw [Fin.sum_univ_succ] at hrow0
      have : ∑ i : Fin n, β i = a * ∑ i : Fin n, S 0 i.succ := by
        simp [β, Finset.mul_sum]
      rw [this]
      have hle : ∑ i : Fin n, S 0 i.succ ≤ lam0 := by dsimp [lam0]; linarith
      calc
        a * ∑ i : Fin n, S 0 i.succ ≤ a * lam0 :=
          mul_le_mul_of_nonneg_left hle (le_of_lt ha_pos)
        _ = 1 := by rw [mul_comm, hlam_a]
    let r0 : Fin n → ℝ := fun i => S i.succ 0
    have hr0_nonneg : ∀ i, 0 ≤ r0 i := fun i =>
      hS_sub.offDiag_nonneg i.succ 0 (Fin.succ_ne_zero i)
    let T₁ : Matrix (Fin n) (Fin n) ℝ := fun i j => S i.succ j.succ
    have hT₁ : IsSubgenerator T₁ := hS_sub.tailSubgenerator
    let e₁ : Fin n → ℝ := fun i => -∑ x : Fin (n + 1), S i.succ x
    have he₁_nonneg : ∀ i, 0 ≤ e₁ i := fun i => neg_nonneg.mpr (hS_sub.rowSum_nonpos i.succ)
    have hT₁_ones : (-T₁) *ᵥ onesVec n = r0 + e₁ := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, onesVec, mul_one, Pi.add_apply]
      simp only [r0, e₁, T₁]
      rw [Finset.sum_neg_distrib, Fin.sum_univ_succ]
      ring
    let h : Fin n → ℝ := (-T₁)⁻¹ *ᵥ r0
    let g : Fin n → ℝ := (-T₁)⁻¹ *ᵥ e₁
    have hAh : (-T₁) *ᵥ h = r0 := by
      dsimp [h]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (-T₁) hT₁.isUnit_neg_det, Matrix.one_mulVec]
    have hAg : (-T₁) *ᵥ g = e₁ := by
      dsimp [g]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (-T₁) hT₁.isUnit_neg_det, Matrix.one_mulVec]
    have hh_nonneg : ∀ i, 0 ≤ h i :=
      hT₁.nonneg_of_neg_mulVec_nonneg (fun i => by rw [hAh]; exact hr0_nonneg i)
    have hg_nonneg : ∀ i, 0 ≤ g i :=
      hT₁.nonneg_of_neg_mulVec_nonneg (fun i => by rw [hAg]; exact he₁_nonneg i)
    have hhg_ones : h + g = onesVec n := by
      apply sub_eq_zero.mp
      apply hT₁.eq_zero_of_neg_mulVec_eq_zero
      rw [Matrix.mulVec_sub, Matrix.mulVec_add, hAh, hAg, hT₁_ones, sub_self]
    have block_eq : ∀ k : ℕ,
        ((-T₁) *ᵥ (fun i => PHRep.momentVec S (k + 1) i.succ) =
          ((k + 1 : ℝ)) • (fun i => PHRep.momentVec S k i.succ) +
            (PHRep.momentVec S (k + 1) 0) • r0) ∧
        (PHRep.momentVec S (k + 1) 0 -
          β ⬝ᵥ (fun i => PHRep.momentVec S (k + 1) i.succ) =
          ((k + 1 : ℝ)) * a * PHRep.momentVec S k 0) := by
      intro k
      constructor
      · ext i
        have hi := congrFun (PHRep.neg_mulVec_momentVec hS_sub k) i.succ
        simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Pi.smul_apply, smul_eq_mul,
          Pi.add_apply] at hi ⊢
        simp only [T₁, r0]
        rw [Fin.sum_univ_succ] at hi
        linarith
      · have h0 := congrFun (PHRep.neg_mulVec_momentVec hS_sub k) 0
        simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Pi.smul_apply, smul_eq_mul] at h0
        rw [Fin.sum_univ_succ] at h0
        have hmul := congrArg (fun z => a * z) h0
        have hsum_β : a * ∑ i : Fin n, -S 0 i.succ * PHRep.momentVec S (k + 1) i.succ =
            -(β ⬝ᵥ (fun i => PHRep.momentVec S (k + 1) i.succ)) := by
          simp only [dotProduct, β, Finset.mul_sum]
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
        have hhead : a * (-S 0 0 * PHRep.momentVec S (k + 1) 0) =
            PHRep.momentVec S (k + 1) 0 := by
          change a * (lam0 * PHRep.momentVec S (k + 1) 0) = _
          calc
            a * (lam0 * PHRep.momentVec S (k + 1) 0) =
                (lam0 * a) * PHRep.momentVec S (k + 1) 0 := by ring
            _ = PHRep.momentVec S (k + 1) 0 := by rw [hlam_a, one_mul]
        linarith
    have hξ1 : (fun i => PHRep.momentVec S 1 i.succ) =
        hMomVec T₁ h 1 + hMomVec T₁ g 1 + h := by
      apply sub_eq_zero.mp
      apply hT₁.eq_zero_of_neg_mulVec_eq_zero
      rw [Matrix.mulVec_sub, (block_eq 0).1, hM1, Matrix.mulVec_add, Matrix.mulVec_add,
        neg_mulVec_hMomVec hT₁ h 0, neg_mulVec_hMomVec hT₁ g 0, hAh]
      ext i
      have hone := congrFun hhg_ones i
      simp only [PHRep.momentVec, hMomVec, onesVec, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Nat.cast_zero, zero_add, one_mul] at hone ⊢
      linarith
    have hξ2 : (fun i => PHRep.momentVec S 2 i.succ) =
        hMomVec T₁ h 2 + hMomVec T₁ g 2 + (2 : ℝ) • hMomVec T₁ h 1 + m2 • h := by
      apply sub_eq_zero.mp
      apply hT₁.eq_zero_of_neg_mulVec_eq_zero
      rw [Matrix.mulVec_sub, (block_eq 1).1, ← hm2_def, hξ1]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, neg_mulVec_hMomVec hT₁, hAh]
      ext i
      simp only [hMomVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, Nat.cast_one, Nat.cast_zero]
      ring
    have hξ3 : (fun i => PHRep.momentVec S 3 i.succ) =
        hMomVec T₁ h 3 + hMomVec T₁ g 3 + (3 : ℝ) • hMomVec T₁ h 2 +
          (3 * m2) • hMomVec T₁ h 1 + m3 • h := by
      apply sub_eq_zero.mp
      apply hT₁.eq_zero_of_neg_mulVec_eq_zero
      rw [Matrix.mulVec_sub, (block_eq 2).1, ← hm3_def, hξ2]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, neg_mulVec_hMomVec hT₁, hAh]
      ext i
      simp only [hMomVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
      ring
    let p : ℝ := β ⬝ᵥ h
    let q : ℝ := 1 - p
    let u1 : ℝ := β ⬝ᵥ hMomVec T₁ h 1
    let u2 : ℝ := β ⬝ᵥ hMomVec T₁ h 2
    let u3 : ℝ := β ⬝ᵥ hMomVec T₁ h 3
    let v1 : ℝ := β ⬝ᵥ hMomVec T₁ g 1
    let v2 : ℝ := β ⬝ᵥ hMomVec T₁ g 2
    let v3 : ℝ := β ⬝ᵥ hMomVec T₁ g 3
    have hp_nonneg : 0 ≤ p :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hβ_nonneg i) (hh_nonneg i))
    have hu1_nonneg : 0 ≤ u1 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hβ_nonneg i) (hMomVec_nonneg hT₁ hh_nonneg 1 i))
    have hu2_nonneg : 0 ≤ u2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hβ_nonneg i) (hMomVec_nonneg hT₁ hh_nonneg 2 i))
    have hu3_nonneg : 0 ≤ u3 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hβ_nonneg i) (hMomVec_nonneg hT₁ hh_nonneg 3 i))
    have hv1_nonneg : 0 ≤ v1 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hβ_nonneg i) (hMomVec_nonneg hT₁ hg_nonneg 1 i))
    have hq_eq : q = a + u1 + v1 := by
      have hr := (block_eq 0).2
      rw [hM1, PHRep.momentVec, onesVec, hξ1] at hr
      simp only [dotProduct_add, Nat.cast_zero, zero_add, one_mul, mul_one] at hr
      dsimp [q, p, u1, v1] at hr ⊢
      linarith
    have hq_pos : 0 < q := by linarith
    have hβg_le_q : β ⬝ᵥ g ≤ q := by
      have : p + β ⬝ᵥ g = ∑ i : Fin n, β i := by
        calc
          β ⬝ᵥ h + β ⬝ᵥ g = β ⬝ᵥ (h + g) := (dotProduct_add β h g).symm
          _ = β ⬝ᵥ onesVec n := by rw [hhg_ones]
          _ = ∑ i : Fin n, β i := by simp [dotProduct, onesVec]
      dsimp [q]
      linarith
    have hqm2 : q * m2 = 2 * (a + u1) + u2 + v2 := by
      have hr := (block_eq 1).2
      rw [← hm2_def, hM1, hξ2] at hr
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, Nat.cast_one, mul_one] at hr
      dsimp [q, p, u1, u2, v2] at hr ⊢
      linarith
    have hqm3 : q * m3 = 3 * (a + u1) * m2 + 3 * u2 + u3 + v3 := by
      have hr := (block_eq 2).2
      rw [← hm3_def, ← hm2_def, hξ3] at hr
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, Nat.cast_ofNat] at hr
      dsimp [q, p, u1, u2, u3, v3] at hr ⊢
      linarith
    have ih_sub : ∀ m, 1 ≤ m → m ≤ n → PHBoundsAt m :=
      fun m hm1 hm_le => ih m (by omega) hm1
    have hAh_nonneg : ∀ i, 0 ≤ ((-T₁) *ᵥ h) i := fun i => by rw [hAh]; exact hr0_nonneg i
    have hAg_nonneg : ∀ i, 0 ≤ ((-T₁) *ᵥ g) i := fun i => by rw [hAg]; exact he₁_nonneg i
    -- Sub-representation bounds for `h` (using denominator `p + 1 > 0`) and `g` (denominator `q > 0`)
    have hp1_pos : 0 < p + 1 := by linarith
    have hU_sub := doob_sub_bounds hn1 ih_sub T₁ hT₁ h hh_nonneg hAh_nonneg β hβ_nonneg
      (p + 1) hp1_pos (by dsimp [p]; linarith)
    have hu_ratio : ((n + 2 : ℝ) / (n + 1)) * u2 ^ 2 ≤ u1 * u3 := by
      have hrat := hU_sub.2.2.1
      change ((n + 2 : ℝ) / (n + 1)) * (u2 / (p + 1)) ^ 2 ≤ (u1 / (p + 1)) * (u3 / (p + 1)) at hrat
      have hp1_sq : 0 ≤ (p + 1) ^ 2 := sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hrat hp1_sq
      have hp1_ne : p + 1 ≠ 0 := ne_of_gt hp1_pos
      have hcl : (p + 1) ^ 2 * (((n + 2 : ℝ) / (n + 1)) * (u2 / (p + 1)) ^ 2) =
          ((n + 2 : ℝ) / (n + 1)) * u2 ^ 2 := by field_simp
      have hcr : (p + 1) ^ 2 * (u1 / (p + 1) * (u3 / (p + 1))) = u1 * u3 := by field_simp
      rw [hcl, hcr] at hmul
      exact hmul
    obtain ⟨hw0_BV3, hB_lb, hwV3, hB_eq_V3⟩ :=
      doob_sub_bounds hn1 ih_sub T₁ hT₁ g hg_nonneg hAg_nonneg β hβ_nonneg q hq_pos hβg_le_q
    let d : ℝ := (a + u1) / q
    let w : ℝ := v1 / q
    let u : ℝ := u2 / q
    let B : ℝ := v2 / q
    let U3 : ℝ := u3 / q
    let V3 : ℝ := v3 / q
    have hd_pos : 0 < d := div_pos (by linarith) hq_pos
    have hw_nonneg : 0 ≤ w := div_nonneg hv1_nonneg (le_of_lt hq_pos)
    have hdw : d + w = 1 := by
      dsimp [d, w]; rw [← add_div, div_eq_one_iff_eq (ne_of_gt hq_pos)]; linarith
    have hu_nonneg : 0 ≤ u := div_nonneg hu2_nonneg (le_of_lt hq_pos)
    have hU3_nonneg : 0 ≤ U3 := div_nonneg hu3_nonneg (le_of_lt hq_pos)
    have hq_ne : q ≠ 0 := ne_of_gt hq_pos
    have hm2_decomp : m2 = 2 * d + u + B := by
      dsimp [d, u, B]; field_simp; linarith
    have hm3_decomp : m3 = 3 * d * m2 + 3 * u + U3 + V3 := by
      dsimp [d, u, U3, V3]; field_simp; linarith
    have hdU3 : ((n + 2 : ℝ) / (n + 1)) * u ^ 2 ≤ d * U3 := by
      have hu1q_le : u1 / q ≤ d := by
        dsimp [d]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hq_pos)
      have h1 : ((n + 2 : ℝ) / (n + 1)) * u ^ 2 ≤ (u1 / q) * U3 := by
        dsimp [u, U3]
        have hq2 : 0 < q ^ 2 := sq_pos_of_pos hq_pos
        rw [div_pow, mul_div_assoc', div_mul_div_comm, ← sq]
        exact div_le_div_of_nonneg_right hu_ratio (le_of_lt hq2)
      exact le_trans h1 (mul_le_mul_of_nonneg_right hu1q_le hU3_nonneg)
    have hu0_U3 : u = 0 → U3 = 0 := by
      intro hu0
      have hu2_0 : u2 = 0 := (div_eq_zero_iff.mp hu0).resolve_right hq_ne
      have hu3_0 : u3 = 0 :=
        (dot_hMomVec_vanish_of_second_zero hT₁ hh_nonneg hAh_nonneg hβ_nonneg hu2_0).2.2
      simp [U3, hu3_0]
    exact algebraic_schur_step n hn1 d w u B U3 V3 m2 m3 hd_pos hw_nonneg hdw
      hu_nonneg hU3_nonneg hm2_decomp hm3_decomp hdU3 hu0_U3
      hw0_BV3 hB_lb hwV3 hB_eq_V3

private lemma single_state_bounds {N : ℕ} (hN : 1 ≤ N)
    (ih : ∀ m < N, 1 ≤ m → PHBoundsAt m)
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : IsSubgenerator T) (i₀ : Fin N) :
    let μ₁ := PHRep.momentVec T 1 i₀
    let μ₂ := PHRep.momentVec T 2 i₀
    let μ₃ := PHRep.momentVec T 3 i₀
    (((N + 1 : ℝ) / N) * μ₁ ^ 2 ≤ μ₂) ∧
    (((N + 2 : ℝ) / (N + 1)) * μ₂ ^ 2 ≤ μ₁ * μ₃) ∧
    ((μ₂ = ((N + 1 : ℝ) / N) * μ₁ ^ 2 ∨
      μ₁ * μ₃ = ((N + 2 : ℝ) / (N + 1)) * μ₂ ^ 2) →
      μ₂ = ((N + 1 : ℝ) / N) * μ₁ ^ 2 ∧
      μ₃ = (((N + 1 : ℝ) * (N + 2 : ℝ)) / (N : ℝ) ^ 2) * μ₁ ^ 3) := by
  let P₀ : PHRep N :=
    { α := fun i => if i = i₀ then 1 else 0
      T := T
      α_nonneg := fun i => by split_ifs <;> norm_num
      α_sum_le_one := by simp
      subgen := hT }
  have hP₀_m : ∀ k : ℕ, P₀.rawMoment (k + 1) = PHRep.momentVec T (k + 1) i₀ := by
    intro k
    simp [PHRep.rawMoment, P₀, dotProduct]
  have hμ₁_pos : 0 < PHRep.momentVec T 1 i₀ := PHRep.momentVec_pos hT 1 i₀
  let z0 : Fin N := ⟨0, by omega⟩
  let P₁ : PHRep N := (P₀.reindex (Equiv.swap z0 i₀)).scale
    (PHRep.momentVec T 1 i₀)⁻¹ (inv_pos.mpr hμ₁_pos)
  have hP₁_m1 : P₁.m1 = 1 := by
    dsimp [P₁]
    rw [PHRep.scale_m1, PHRep.m1, PHRep.reindex_rawMoment, hP₀_m 0]
    exact inv_mul_cancel₀ (ne_of_gt hμ₁_pos)
  have hP₁_m2 : P₁.m2 = (PHRep.momentVec T 1 i₀)⁻¹ ^ 2 * PHRep.momentVec T 2 i₀ := by
    dsimp [P₁]
    rw [PHRep.scale_m2, PHRep.m2, PHRep.reindex_rawMoment, hP₀_m 1]
  have hP₁_m3 : P₁.m3 = (PHRep.momentVec T 1 i₀)⁻¹ ^ 3 * PHRep.momentVec T 3 i₀ := by
    dsimp [P₁]
    rw [PHRep.scale_m3, PHRep.m3, PHRep.reindex_rawMoment, hP₀_m 2]
  have hP₁_α : P₁.α = fun i => if i = z0 then 1 else 0 := by
    ext i
    dsimp [P₁, PHRep.scale, PHRep.reindex, P₀]
    by_cases hi : i = z0
    · subst hi; simp
    · have hne : Equiv.swap z0 i₀ i ≠ i₀ := by
        intro h
        have h2 : Equiv.swap z0 i₀ (Equiv.swap z0 i₀ i) = Equiv.swap z0 i₀ i₀ :=
          congrArg (Equiv.swap z0 i₀) h
        simp at h2
        exact hi h2
      simp [hne, hi]
  have hP₁_vec : ∀ k : ℕ, PHRep.momentVec P₁.T (k + 1) z0 = P₁.rawMoment (k + 1) := by
    intro k
    simp [PHRep.rawMoment, hP₁_α, dotProduct]
  have hM1 : PHRep.momentVec P₁.T 1 z0 = 1 := (hP₁_vec 0).trans hP₁_m1
  obtain ⟨hu1, hu2, hueq⟩ := unit_mean_state_zero_bounds hN ih P₁.T P₁.subgen hM1
  change (N + 1 : ℝ) / N ≤ PHRep.momentVec P₁.T 2 z0 at hu1
  change ((N + 2 : ℝ) / (N + 1)) * (PHRep.momentVec P₁.T 2 z0) ^ 2 ≤
      PHRep.momentVec P₁.T 3 z0 at hu2
  rw [hP₁_vec 1] at hu1 hu2 hueq
  rw [hP₁_vec 2] at hu2 hueq
  change (N + 1 : ℝ) / N ≤ P₁.m2 at hu1
  change ((N + 2 : ℝ) / (N + 1)) * P₁.m2 ^ 2 ≤ P₁.m3 at hu2
  have hμ₁_ne : PHRep.momentVec T 1 i₀ ≠ 0 := ne_of_gt hμ₁_pos
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [hP₁_m2] at hu1
    have := mul_le_mul_of_nonneg_left hu1 (sq_nonneg (PHRep.momentVec T 1 i₀))
    have hcancel : (PHRep.momentVec T 1 i₀) ^ 2 *
        ((PHRep.momentVec T 1 i₀)⁻¹ ^ 2 * PHRep.momentVec T 2 i₀) =
        PHRep.momentVec T 2 i₀ := by field_simp
    rw [hcancel] at this
    linarith
  · rw [hP₁_m2, hP₁_m3] at hu2
    have hpow4 : 0 ≤ (PHRep.momentVec T 1 i₀) ^ 4 := by positivity
    have := mul_le_mul_of_nonneg_left hu2 hpow4
    have hcl : (PHRep.momentVec T 1 i₀) ^ 4 *
        (((N + 2 : ℝ) / (N + 1)) *
          ((PHRep.momentVec T 1 i₀)⁻¹ ^ 2 * PHRep.momentVec T 2 i₀) ^ 2) =
        ((N + 2 : ℝ) / (N + 1)) * (PHRep.momentVec T 2 i₀) ^ 2 := by field_simp
    have hcr : (PHRep.momentVec T 1 i₀) ^ 4 *
        ((PHRep.momentVec T 1 i₀)⁻¹ ^ 3 * PHRep.momentVec T 3 i₀) =
        PHRep.momentVec T 1 i₀ * PHRep.momentVec T 3 i₀ := by field_simp
    rw [hcl, hcr] at this
    exact this
  · intro hor
    have hor' : PHRep.momentVec P₁.T (1 + 1) z0 = (N + 1 : ℝ) / N ∨
        PHRep.momentVec P₁.T (2 + 1) z0 =
          ((N + 2 : ℝ) / (N + 1)) * (PHRep.momentVec P₁.T (1 + 1) z0) ^ 2 := by
      rw [hP₁_vec 1, hP₁_vec 2]
      change P₁.m2 = (N + 1 : ℝ) / N ∨ P₁.m3 = ((N + 2 : ℝ) / (N + 1)) * P₁.m2 ^ 2
      rcases hor with h_a | h_b
      · left; rw [hP₁_m2, h_a]; field_simp
      · right
        rw [hP₁_m2, hP₁_m3]
        have : PHRep.momentVec T 3 i₀ =
            (((N + 2 : ℝ) / (N + 1)) * (PHRep.momentVec T 2 i₀) ^ 2) /
              PHRep.momentVec T 1 i₀ := by
          rw [← h_b]; field_simp
        rw [this]; field_simp
    rw [hP₁_vec 1, hP₁_vec 2] at hor'
    rcases hueq hor' with ⟨he2, he3⟩
    change P₁.m2 = (N + 1 : ℝ) / N at he2
    change P₁.m3 = (((N + 1 : ℝ) * (N + 2 : ℝ)) / (N : ℝ) ^ 2) at he3
    rw [hP₁_m2] at he2
    rw [hP₁_m3] at he3
    constructor
    · calc
        PHRep.momentVec T 2 i₀ =
            (PHRep.momentVec T 1 i₀) ^ 2 *
              ((PHRep.momentVec T 1 i₀)⁻¹ ^ 2 * PHRep.momentVec T 2 i₀) := by field_simp
        _ = ((N + 1 : ℝ) / N) * (PHRep.momentVec T 1 i₀) ^ 2 := by rw [he2]; ring
    · calc
        PHRep.momentVec T 3 i₀ =
            (PHRep.momentVec T 1 i₀) ^ 3 *
              ((PHRep.momentVec T 1 i₀)⁻¹ ^ 3 * PHRep.momentVec T 3 i₀) := by field_simp
        _ = (((N + 1 : ℝ) * (N + 2 : ℝ)) / (N : ℝ) ^ 2) *
              (PHRep.momentVec T 1 i₀) ^ 3 := by rw [he3]; ring

private lemma mixture_lift_bounds {N : ℕ} (hN : 1 ≤ N)
    (single_state : ∀ (T : Matrix (Fin N) (Fin N) ℝ) (_hT : IsSubgenerator T) (i₀ : Fin N),
      let μ₁ := PHRep.momentVec T 1 i₀
      let μ₂ := PHRep.momentVec T 2 i₀
      let μ₃ := PHRep.momentVec T 3 i₀
      (((N + 1 : ℝ) / N) * μ₁ ^ 2 ≤ μ₂) ∧
      (((N + 2 : ℝ) / (N + 1)) * μ₂ ^ 2 ≤ μ₁ * μ₃) ∧
      ((μ₂ = ((N + 1 : ℝ) / N) * μ₁ ^ 2 ∨
        μ₁ * μ₃ = ((N + 2 : ℝ) / (N + 1)) * μ₂ ^ 2) →
        μ₂ = ((N + 1 : ℝ) / N) * μ₁ ^ 2 ∧
        μ₃ = (((N + 1 : ℝ) * (N + 2 : ℝ)) / (N : ℝ) ^ 2) * μ₁ ^ 3)) :
    PHBoundsAt N := by
  intro P hPm1_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hN1_ne : (N : ℝ) + 1 ≠ 0 := ne_of_gt hN1_pos
  have hN2_pos : (0 : ℝ) < (N : ℝ) + 2 := by linarith
  have hb_pos : 0 < (N + 1 : ℝ) / N := div_pos hN1_pos hN_pos
  have hc_pos : 0 < (N + 2 : ℝ) / (N + 1) := div_pos hN2_pos hN1_pos
  let s : ℝ := ∑ i : Fin N, P.α i
  have hs_le1 : s ≤ 1 := P.α_sum_le_one
  obtain ⟨i_pos, hi_pos⟩ := (PHRep.m1_pos_iff P).mp hPm1_pos
  have hs_pos : 0 < s := by
    dsimp [s]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_pos)]
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i_pos, P.α j :=
      Finset.sum_nonneg (fun j _ => P.α_nonneg j)
    linarith
  let μ1 : Fin N → ℝ := PHRep.momentVec P.T 1
  let μ2 : Fin N → ℝ := PHRep.momentVec P.T 2
  let μ3 : Fin N → ℝ := PHRep.momentVec P.T 3
  have hμ1_pos : ∀ i, 0 < μ1 i := PHRep.momentVec_pos P.subgen 1
  have hsum_m2_ge : ((N + 1 : ℝ) / N) * (∑ i : Fin N, P.α i * (μ1 i) ^ 2) ≤ P.m2 := by
    simp only [PHRep.m2, PHRep.rawMoment, dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := (single_state P.T P.subgen i).1
    calc
      ((N + 1 : ℝ) / N) * (P.α i * (μ1 i) ^ 2) =
          P.α i * (((N + 1 : ℝ) / N) * (μ1 i) ^ 2) := by ring
      _ ≤ P.α i * μ2 i := mul_le_mul_of_nonneg_left hi (P.α_nonneg i)
  have hcs1 : P.m1 ^ 2 ≤ s * (∑ i : Fin N, P.α i * (μ1 i) ^ 2) :=
    Core.Analysis.weighted_sum_sq_le Finset.univ P.α μ1 (fun i _ => P.α_nonneg i)
  have hsum_sq_nonneg : 0 ≤ ∑ i : Fin N, P.α i * (μ1 i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (P.α_nonneg i) (sq_nonneg _))
  have hs_mul_le : s * (∑ i : Fin N, P.α i * (μ1 i) ^ 2) ≤ ∑ i : Fin N, P.α i * (μ1 i) ^ 2 := by
    nlinarith
  have hvar_mix : ((N + 1 : ℝ) / N) * P.m1 ^ 2 ≤ P.m2 := by
    have h1 : ((N + 1 : ℝ) / N) * P.m1 ^ 2 ≤
        ((N + 1 : ℝ) / N) * (∑ i : Fin N, P.α i * (μ1 i) ^ 2) :=
      mul_le_mul_of_nonneg_left (le_trans hcs1 hs_mul_le) (le_of_lt hb_pos)
    exact le_trans h1 hsum_m2_ge
  let wt : Fin N → ℝ := fun i => P.α i * μ1 i
  let rt : Fin N → ℝ := fun i => μ2 i / μ1 i
  have hwt_nonneg : ∀ i, 0 ≤ wt i := fun i =>
    mul_nonneg (P.α_nonneg i) (le_of_lt (hμ1_pos i))
  have hwt_sum : ∑ i : Fin N, wt i = P.m1 := rfl
  have hwt_rt_sum : ∑ i : Fin N, wt i * rt i = P.m2 := by
    change (∑ i : Fin N, (P.α i * μ1 i) * (μ2 i / μ1 i)) = ∑ i : Fin N, P.α i * μ2 i
    apply Finset.sum_congr rfl
    intro i _
    have hne : μ1 i ≠ 0 := ne_of_gt (hμ1_pos i)
    field_simp
  have hwt_rt2 : ∀ i : Fin N, wt i * (rt i) ^ 2 = P.α i * ((μ2 i) ^ 2 / μ1 i) := by
    intro i
    dsimp [wt, rt]
    have hne : μ1 i ≠ 0 := ne_of_gt (hμ1_pos i)
    field_simp
  have hcs2 : P.m2 ^ 2 ≤ P.m1 * (∑ i : Fin N, P.α i * ((μ2 i) ^ 2 / μ1 i)) := by
    have h := Core.Analysis.weighted_sum_sq_le Finset.univ wt rt (fun i _ => hwt_nonneg i)
    rw [hwt_rt_sum, hwt_sum] at h
    simpa only [hwt_rt2] using h
  have hsum_m3_ge :
      ((N + 2 : ℝ) / (N + 1)) * (∑ i : Fin N, P.α i * ((μ2 i) ^ 2 / μ1 i)) ≤ P.m3 := by
    simp only [PHRep.m3, PHRep.rawMoment, dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := (single_state P.T P.subgen i).2.1
    have hi_div : ((N + 2 : ℝ) / (N + 1)) * ((μ2 i) ^ 2 / μ1 i) ≤ μ3 i := by
      rw [mul_div_assoc']
      exact (div_le_iff₀ (hμ1_pos i)).mpr (by rw [mul_comm (μ3 i) (μ1 i)]; exact hi)
    calc
      ((N + 2 : ℝ) / (N + 1)) * (P.α i * ((μ2 i) ^ 2 / μ1 i)) =
          P.α i * (((N + 2 : ℝ) / (N + 1)) * ((μ2 i) ^ 2 / μ1 i)) := by ring
      _ ≤ P.α i * μ3 i := mul_le_mul_of_nonneg_left hi_div (P.α_nonneg i)
  have hrat_mix : ((N + 2 : ℝ) / (N + 1)) * P.m2 ^ 2 ≤ P.m1 * P.m3 := by
    have h1 : ((N + 2 : ℝ) / (N + 1)) * P.m2 ^ 2 ≤
        ((N + 2 : ℝ) / (N + 1)) * (P.m1 * ∑ i : Fin N, P.α i * ((μ2 i) ^ 2 / μ1 i)) :=
      mul_le_mul_of_nonneg_left hcs2 (le_of_lt hc_pos)
    have h2 : P.m1 * (((N + 2 : ℝ) / (N + 1)) * ∑ i : Fin N, P.α i * ((μ2 i) ^ 2 / μ1 i)) ≤
        P.m1 * P.m3 :=
      mul_le_mul_of_nonneg_left hsum_m3_ge (le_of_lt hPm1_pos)
    linarith
  refine ⟨hvar_mix, hrat_mix, ?_, ?_⟩
  · intro hvar_eq
    have hsum_sq_pos : 0 < ∑ i : Fin N, P.α i * (μ1 i) ^ 2 := by
      have : P.m1 ^ 2 ≤ ∑ i : Fin N, P.α i * (μ1 i) ^ 2 := le_trans hcs1 hs_mul_le
      exact lt_of_lt_of_le (sq_pos_of_pos hPm1_pos) this
    have hs_eq1 : s = 1 := by
      by_contra hs_ne
      have hs_lt : s < 1 := lt_of_le_of_ne hs_le1 hs_ne
      have hstrict : s * (∑ i : Fin N, P.α i * (μ1 i) ^ 2) <
          ∑ i : Fin N, P.α i * (μ1 i) ^ 2 := by nlinarith
      have : ((N + 1 : ℝ) / N) * P.m1 ^ 2 <
          ((N + 1 : ℝ) / N) * (∑ i : Fin N, P.α i * (μ1 i) ^ 2) :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hcs1 hstrict) hb_pos
      linarith
    have hcs1_eq : (∑ i : Fin N, P.α i * μ1 i) ^ 2 =
        (∑ i : Fin N, P.α i) * (∑ i : Fin N, P.α i * (μ1 i) ^ 2) := by
      have h1 : P.m1 ^ 2 = ∑ i : Fin N, P.α i * (μ1 i) ^ 2 := by nlinarith
      change P.m1 ^ 2 = s * (∑ i : Fin N, P.α i * (μ1 i) ^ 2)
      rw [hs_eq1, one_mul, h1]
    have hμ1_const : ∀ i : Fin N, 0 < P.α i → μ1 i = P.m1 := by
      intro i hαi
      have hc := Core.Analysis.eq_weighted_mean_of_sq_eq Finset.univ P.α μ1 (fun j _ => P.α_nonneg j)
        hs_pos hcs1_eq i (Finset.mem_univ i) hαi
      change μ1 i = P.m1 / s at hc
      rw [hs_eq1, div_one] at hc
      exact hc
    have hsum_m2_eq :
        ∑ i : Fin N, (P.α i * μ2 i - P.α i * (((N + 1 : ℝ) / N) * (μ1 i) ^ 2)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin N, P.α i * (((N + 1 : ℝ) / N) * (μ1 i) ^ 2) =
          ((N + 1 : ℝ) / N) * (∑ i : Fin N, P.α i * (μ1 i) ^ 2) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      change P.m2 - _ = 0
      rw [h1]
      nlinarith
    have hμ3_each : ∀ i : Fin N,
        P.α i * μ3 i = P.α i * ((((N + 1 : ℝ) * (N + 2 : ℝ)) / (N : ℝ) ^ 2) * P.m1 ^ 3) := by
      intro i
      rcases eq_or_lt_of_le (P.α_nonneg i) with hα0 | hαpos
      · simp [← hα0]
      · have hterm0 : P.α i * μ2 i - P.α i * (((N + 1 : ℝ) / N) * (μ1 i) ^ 2) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr
            (mul_le_mul_of_nonneg_left (single_state P.T P.subgen j).1 (P.α_nonneg j)))).mp
            hsum_m2_eq i (Finset.mem_univ i)
        have hμ2i : μ2 i = ((N + 1 : ℝ) / N) * (μ1 i) ^ 2 := by
          have : P.α i * (μ2 i - ((N + 1 : ℝ) / N) * (μ1 i) ^ 2) = 0 := by linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (ne_of_gt hαpos))
        have hμ3i : μ3 i = (((N + 1 : ℝ) * (N + 2 : ℝ)) / (N : ℝ) ^ 2) * (μ1 i) ^ 3 :=
          ((single_state P.T P.subgen i).2.2 (Or.inl hμ2i)).2
        rw [hμ3i, hμ1_const i hαpos]
    refine ⟨hs_eq1, ?_⟩
    calc
      P.m3 = ∑ i : Fin N, P.α i * μ3 i := rfl
      _ = ∑ i : Fin N, P.α i * ((((N + 1 : ℝ) * (N + 2 : ℝ)) / (N : ℝ) ^ 2) * P.m1 ^ 3) :=
            Finset.sum_congr rfl (fun i _ => hμ3_each i)
      _ = (∑ i : Fin N, P.α i) * ((((N + 1 : ℝ) * (N + 2 : ℝ)) / (N : ℝ) ^ 2) * P.m1 ^ 3) := by
            rw [← Finset.sum_mul]
      _ = (((N + 1 : ℝ) * (N + 2 : ℝ)) / (N : ℝ) ^ 2) * P.m1 ^ 3 := by
            change s * _ = _; rw [hs_eq1, one_mul]
  · intro hrat_eq
    have hPm2_pos : 0 < P.m2 :=
      lt_of_lt_of_le (mul_pos hb_pos (sq_pos_of_pos hPm1_pos)) hvar_mix
    have hcs2_eq : (∑ i : Fin N, wt i * rt i) ^ 2 =
        (∑ i : Fin N, wt i) * (∑ i : Fin N, wt i * (rt i) ^ 2) := by
      rw [hwt_rt_sum, hwt_sum]
      simp_rw [hwt_rt2]
      apply le_antisymm hcs2
      have : P.m1 * (((N + 2 : ℝ) / (N + 1)) * ∑ i : Fin N, P.α i * ((μ2 i) ^ 2 / μ1 i)) ≤
          P.m1 * P.m3 :=
        mul_le_mul_of_nonneg_left hsum_m3_ge (le_of_lt hPm1_pos)
      rw [hrat_eq] at this
      have h1 : ((N + 2 : ℝ) / (N + 1)) *
          (P.m1 * ∑ i : Fin N, P.α i * ((μ2 i) ^ 2 / μ1 i)) ≤
          ((N + 2 : ℝ) / (N + 1)) * P.m2 ^ 2 := by linarith
      exact le_of_mul_le_mul_left h1 hc_pos
    have hrt_const : ∀ i : Fin N, 0 < P.α i → μ2 i / μ1 i = P.m2 / P.m1 := by
      intro i hαi
      have hwti : 0 < wt i := mul_pos hαi (hμ1_pos i)
      have hwt_pos : 0 < ∑ j : Fin N, wt j := by rw [hwt_sum]; exact hPm1_pos
      have hc := Core.Analysis.eq_weighted_mean_of_sq_eq Finset.univ wt rt (fun j _ => hwt_nonneg j)
        hwt_pos hcs2_eq i (Finset.mem_univ i) hwti
      rw [hwt_rt_sum, hwt_sum] at hc
      exact hc
    have hsum_m3_eq :
        ∑ i : Fin N, (P.α i * μ3 i -
          P.α i * (((N + 2 : ℝ) / (N + 1)) * ((μ2 i) ^ 2 / μ1 i))) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin N, P.α i * (((N + 2 : ℝ) / (N + 1)) * ((μ2 i) ^ 2 / μ1 i)) =
          ((N + 2 : ℝ) / (N + 1)) * ∑ i : Fin N, P.α i * ((μ2 i) ^ 2 / μ1 i) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      change P.m3 - _ = 0
      rw [h1]
      have hcs2_val : P.m2 ^ 2 = P.m1 * ∑ i : Fin N, P.α i * ((μ2 i) ^ 2 / μ1 i) := by
        simpa only [hwt_rt_sum, hwt_sum, hwt_rt2] using hcs2_eq
      have : P.m1 * (P.m3 - ((N + 2 : ℝ) / (N + 1)) *
          ∑ i : Fin N, P.α i * ((μ2 i) ^ 2 / μ1 i)) = 0 := by
        nlinarith
      exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hPm1_pos)
    let L : ℝ := (P.m2 / P.m1) / ((N + 1 : ℝ) / N)
    have hL_pos : 0 < L := div_pos (div_pos hPm2_pos hPm1_pos) hb_pos
    have hμ_all : ∀ i : Fin N, 0 < P.α i →
        μ1 i = L ∧
        μ2 i = ((N + 1 : ℝ) / N) * L ^ 2 ∧
        μ3 i = (((N + 1 : ℝ) * (N + 2 : ℝ)) / (N : ℝ) ^ 2) * L ^ 3 := by
      intro i hαpos
      have hnonneg_each : ∀ j : Fin N,
          0 ≤ P.α j * μ3 j - P.α j * (((N + 2 : ℝ) / (N + 1)) * ((μ2 j) ^ 2 / μ1 j)) := by
        intro j
        apply sub_nonneg.mpr
        apply mul_le_mul_of_nonneg_left _ (P.α_nonneg j)
        rw [mul_div_assoc']
        exact (div_le_iff₀ (hμ1_pos j)).mpr
          (by rw [mul_comm (μ3 j) (μ1 j)]; exact (single_state P.T P.subgen j).2.1)
      have hterm0 : P.α i * μ3 i -
          P.α i * (((N + 2 : ℝ) / (N + 1)) * ((μ2 i) ^ 2 / μ1 i)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg_each j)).mp
          hsum_m3_eq i (Finset.mem_univ i)
      have hrat_i : μ1 i * μ3 i = ((N + 2 : ℝ) / (N + 1)) * (μ2 i) ^ 2 := by
        have h1 : μ3 i = ((N + 2 : ℝ) / (N + 1)) * ((μ2 i) ^ 2 / μ1 i) := by
          have : P.α i * (μ3 i - ((N + 2 : ℝ) / (N + 1)) * ((μ2 i) ^ 2 / μ1 i)) = 0 := by
            linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (ne_of_gt hαpos))
        rw [h1]
        have hne : μ1 i ≠ 0 := ne_of_gt (hμ1_pos i)
        field_simp
      have hss := (single_state P.T P.subgen i).2.2 (Or.inr hrat_i)
      have heq2 : μ2 i = ((N + 1 : ℝ) / N) * (μ1 i) ^ 2 := hss.1
      have heq3 : μ3 i = (((N + 1 : ℝ) * (N + 2 : ℝ)) / (N : ℝ) ^ 2) * (μ1 i) ^ 3 := hss.2
      have hrt_i := hrt_const i hαpos
      have hμ1_eq_L : μ1 i = L := by
        dsimp [L]
        rw [← hrt_i, heq2]
        have hne1 : μ1 i ≠ 0 := ne_of_gt (hμ1_pos i)
        field_simp
      rw [hμ1_eq_L] at heq2 heq3
      exact ⟨hμ1_eq_L, heq2, heq3⟩
    refine ⟨s, L, hs_pos, hs_le1, hL_pos, fun haf => haf, ?_, ?_, ?_⟩
    · calc
        P.m1 = ∑ i : Fin N, P.α i * μ1 i := rfl
        _ = ∑ i : Fin N, P.α i * L := by
              apply Finset.sum_congr rfl; intro i _
              rcases eq_or_lt_of_le (P.α_nonneg i) with h0 | hp
              · simp [← h0]
              · rw [(hμ_all i hp).1]
        _ = s * L := by rw [← Finset.sum_mul]
    · calc
        P.m2 = ∑ i : Fin N, P.α i * μ2 i := rfl
        _ = ∑ i : Fin N, P.α i * (((N + 1 : ℝ) / N) * L ^ 2) := by
              apply Finset.sum_congr rfl; intro i _
              rcases eq_or_lt_of_le (P.α_nonneg i) with h0 | hp
              · simp [← h0]
              · rw [(hμ_all i hp).2.1]
        _ = s * (((N + 1 : ℝ) / N) * L ^ 2) := by rw [← Finset.sum_mul]
    · calc
        P.m3 = ∑ i : Fin N, P.α i * μ3 i := rfl
        _ = ∑ i : Fin N, P.α i * ((((N + 1 : ℝ) * (N + 2 : ℝ)) / (N : ℝ) ^ 2) * L ^ 3) := by
              apply Finset.sum_congr rfl; intro i _
              rcases eq_or_lt_of_le (P.α_nonneg i) with h0 | hp
              · simp [← h0]
              · rw [(hμ_all i hp).2.2]
        _ = s * ((((N + 1 : ℝ) * (N + 2 : ℝ)) / (N : ℝ) ^ 2) * L ^ 3) := by
              rw [← Finset.sum_mul]

/-- Unified inductive theorem establishing for every `N ≥ 1` and every `P : PHRep N` with `P.m1 > 0`:
1. Aldous–Shepp variance bound `((N + 1) / N) * P.m1 ^ 2 ≤ P.m2`,
2. Third-moment ratio bound `((N + 2) / (N + 1)) * P.m2 ^ 2 ≤ P.m1 * P.m3`,
3. Equality characterizations for the first three moments via `N`-phase Erlang and zero-thinned `N`-phase Erlang. -/
theorem ph_bounds_and_erlang_characterization :
    ∀ (N : ℕ), 1 ≤ N → ∀ (P : PHRep N), 0 < P.m1 →
      (((N + 1 : ℝ) / N) * P.m1 ^ 2 ≤ P.m2) ∧
      (((N + 2 : ℝ) / (N + 1)) * P.m2 ^ 2 ≤ P.m1 * P.m3) ∧
      (P.m2 = ((N + 1 : ℝ) / N) * P.m1 ^ 2 →
        P.IsAtomFree ∧ P.m3 = (((N + 1 : ℝ) * (N + 2 : ℝ)) / (N : ℝ) ^ 2) * P.m1 ^ 3) ∧
      (P.m1 * P.m3 = ((N + 2 : ℝ) / (N + 1)) * P.m2 ^ 2 →
        ∃ (s L : ℝ), 0 < s ∧ s ≤ 1 ∧ 0 < L ∧ (P.IsAtomFree → s = 1) ∧
          P.m1 = s * L ∧
          P.m2 = s * (((N + 1 : ℝ) / N) * L ^ 2) ∧
          P.m3 = s * ((((N + 1 : ℝ) * (N + 2 : ℝ)) / (N : ℝ) ^ 2) * L ^ 3)) := by
  have hmain : ∀ N : ℕ, 1 ≤ N → PHBoundsAt N := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
        intro hN
        exact mixture_lift_bounds hN (single_state_bounds hN ih)
  exact hmain

/-- Aldous–Shepp variance theorem for general `n`-state PH representations. -/
theorem ph_variance_bound {n : ℕ} (hn : 1 ≤ n) (P : PHRep n) (hm1 : 0 < P.m1) :
    ((n + 1 : ℝ) / n) * P.m1 ^ 2 ≤ P.m2 :=
  (ph_bounds_and_erlang_characterization n hn P hm1).1

/-- Third-moment ratio theorem for general `n`-state PH representations. -/
theorem ph_ratio_bound {n : ℕ} (hn : 1 ≤ n) (P : PHRep n) (hm1 : 0 < P.m1) :
    ((n + 2 : ℝ) / (n + 1)) * P.m2 ^ 2 ≤ P.m1 * P.m3 :=
  (ph_bounds_and_erlang_characterization n hn P hm1).2.1

/-- Equality in Aldous–Shepp forces an atom-free `n`-phase Erlang moment triple (hence `MatchesAPH false n`). -/
theorem ph_variance_eq_matchesAPH {n : ℕ} (hn : 1 ≤ n) (P : PHRep n) (hm1 : 0 < P.m1)
    (heq : P.m2 = ((n + 1 : ℝ) / n) * P.m1 ^ 2) :
    P.IsAtomFree ∧ MatchesAPH false n P.m1 P.m2 P.m3 := by
  obtain ⟨haf, hm3⟩ := (ph_bounds_and_erlang_characterization n hn P hm1).2.2.1 heq
  obtain ⟨he1, he2, he3⟩ := erlangRep_moments n hn P.m1 hm1
  refine ⟨haf, ⟨erlangRep n hn P.m1 hm1, erlangRep_isAtomFree n hn P.m1 hm1,
    erlangRep_isAcyclic n hn P.m1 hm1, he1, he2.trans heq.symm, he3.trans hm3.symm⟩⟩

/-- Equality in the third-moment ratio bound forces a zero-thinned `n`-phase Erlang moment triple
(`MatchesAPH true n`, and `MatchesAPH false n` with `P.m2 = ((n+1)/n) P.m1^2` if `P.IsAtomFree`). -/
theorem ph_ratio_eq_matchesAPH {n : ℕ} (hn : 1 ≤ n) (P : PHRep n) (hm1 : 0 < P.m1)
    (heq : P.m1 * P.m3 = ((n + 2 : ℝ) / (n + 1)) * P.m2 ^ 2) :
    MatchesAPH true n P.m1 P.m2 P.m3 ∧
      (P.IsAtomFree → P.m2 = ((n + 1 : ℝ) / n) * P.m1 ^ 2 ∧ MatchesAPH false n P.m1 P.m2 P.m3) := by
  obtain ⟨s, L, hs_pos, hs_le1, hL_pos, haf_s, hm1_eq, hm2_eq, hm3_eq⟩ :=
    (ph_bounds_and_erlang_characterization n hn P hm1).2.2.2 heq
  obtain ⟨he1, he2, he3⟩ := erlangRep_moments n hn L hL_pos
  let E := (erlangRep n hn L hL_pos).thin s (le_of_lt hs_pos) hs_le1
  have hE_acyc : IsAcyclic E.T := erlangRep_isAcyclic n hn L hL_pos
  have hE1 : E.m1 = P.m1 := by
    rw [PHRep.m1, PHRep.thin_rawMoment_succ]
    change s * (erlangRep n hn L hL_pos).m1 = P.m1
    rw [he1, hm1_eq]
  have hE2 : E.m2 = P.m2 := by
    rw [PHRep.m2, PHRep.thin_rawMoment_succ]
    change s * (erlangRep n hn L hL_pos).m2 = P.m2
    rw [he2, hm2_eq]
  have hE3 : E.m3 = P.m3 := by
    rw [PHRep.m3, PHRep.thin_rawMoment_succ]
    change s * (erlangRep n hn L hL_pos).m3 = P.m3
    rw [he3, hm3_eq]
  refine ⟨⟨E, trivial, hE_acyc, hE1, hE2, hE3⟩, ?_⟩
  intro haf
  have hs1 : s = 1 := haf_s haf
  subst hs1
  rw [one_mul] at hm1_eq hm2_eq hm3_eq
  subst hm1_eq
  exact ⟨hm2_eq, (ph_variance_eq_matchesAPH hn P hm1 hm2_eq).2⟩

end TruthMines.Results.CyclicPhaseMomentMatching
