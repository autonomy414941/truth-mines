module

public import TruthMines.TwinPrimeParityBarrier.VaughanSiftedDecomposition

/-!
# Type-I CRT Arithmetic-Progression Bijection and Zero-Loss Monotone Abel Summation for Liouville Sums

`VaughanSiftedDecomposition.lean` reduced Vaughan's sifted Type-I contribution on `(D, N]` to
coprime slices `typeISlice D N d e = {n ∈ (D, N] | d ∣ n ∧ e ∣ n + 2}` (`1 ≤ d ≤ U₀ V₀`, `e` odd,
`Coprime d e`) carrying the smooth logarithmic weight
`vaughanUnifiedTypeIConst V₀ d + vaughanUnifiedTypeILog U₀ V₀ d / log n`.

This module eliminates both the coupled two-modulus congruence `d ∣ n ∧ e ∣ n + 2` and the smooth
`1 / log n` weight **unconditionally**, reducing the entire Type-I Vaughan sum to **pure unweighted
single-variable Liouville partial sums in arithmetic progressions**:

1. **Zero-Loss Monotone Non-Negative Abel Summation by Parts
   (`abel_telescoping_sum_range`, `abs_sum_range_antitone_mul_le`,
   `abs_sum_subset_Ioc_antitone_mul_le`)**:
   Proves for every non-negative antitone weight `w_0 ≥ w_1 ≥ … ≥ w_{m-1} ≥ 0` that
   `∑_{j < m} w_j a_j = w_{m-1} S_{m-1} + ∑_{j < m-1} (w_j - w_{j+1}) S_j`, yielding the sharp
   factor-`1` bound `|∑_{j < m} w_j a_j| ≤ w_0 * M_sup` whenever `|S_j| ≤ M_sup`, and transfers it
   to any subset `T ⊆ Ioc A B` via truncated partial sums `T.filter (· ≤ K)`.
2. **Exact CRT Bijection `typeISlice D N d e ↔ apIoc ((D + 2) / e) ((N + 2) / e) d (typeIResidue d e)`
   (`dvd_mul_sub_two_iff_typeIResidue`, `typeISlice_eq_image_apIoc`, `sum_typeISlice_eq_sum_apIoc`)**:
   Whenever `1 ≤ D`, `1 ≤ d`, `1 ≤ e`, and `Coprime d e`, proves that `k ↦ e * k - 2` is an exact
   bijection from the single-modulus progression
   `{k ∈ ((D + 2)/e, (N + 2)/e] | k ≡ 2 e⁻¹ (mod d)}` onto `typeISlice D N d e` with inverse
   `n ↦ (n + 2) / e`.
3. **Unweighted Bombieri–Vinogradov Reduction for Type-I Shifted-Liouville Sums
   (`abs_sum_typeISlice_weighted_liouville_le_unweighted_ap`,
   `abs_sum_unifiedTypeI_oddSieveWeight_le_unweighted_ap`)**:
   Proves that on every coprime `(d, e)` slice (`2 ≤ D`), the `1 / log n`-weighted Type-I sum is
   bounded by `(|c_const(V₀, d)| + |c_log(U₀, V₀, d)| / log D) * M_sup(d, e)`, where `M_sup(d, e)`
   bounds pure unweighted progression sums `|∑_{k ∈ apIoc ((D+2)/e) K d r} λ(k)|`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Zero-Loss Monotone Non-Negative Abel Summation by Parts -/

/-- Exact Abel summation-by-parts telescoping identity on `Finset.range (n + 1)`. -/
theorem abel_telescoping_sum_range (w a : ℕ → ℝ) :
    ∀ n : ℕ,
      (∑ j ∈ Finset.range (n + 1), w j * a j) =
        w n * (∑ i ∈ Finset.range (n + 1), a i) +
          ∑ j ∈ Finset.range n,
            (w j - w (j + 1)) * (∑ i ∈ Finset.range (j + 1), a i) := by
  intro n
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.sum_range_succ (fun j => w j * a j) (n + 1), ih]
      rw [Finset.sum_range_succ (fun j => (w j - w (j + 1)) * ∑ i ∈ Finset.range (j + 1), a i) n]
      have hS : (∑ i ∈ Finset.range (n + 1 + 1), a i) =
          (∑ i ∈ Finset.range (n + 1), a i) + a (n + 1) :=
        Finset.sum_range_succ a (n + 1)
      rw [hS]
      ring

private lemma abel_weight_telescoping (w : ℕ → ℝ) :
    ∀ n : ℕ, w n + (∑ j ∈ Finset.range n, (w j - w (j + 1))) = w 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      ring

/-- **Sharp Factor-`1` Monotone Non-Negative Abel Partial-Summation Bound**:
If `w` is non-negative and antitone on `0, …, m - 1` (`0 ≤ w 0`) and every partial sum
`∑_{i ≤ j} a_i` (`j < m`) has magnitude `≤ M_sup` (`0 ≤ M_sup`), then
`|∑_{j < m} w_j a_j| ≤ w_0 * M_sup`. -/
theorem abs_sum_range_antitone_mul_le
    (m : ℕ) (w a : ℕ → ℝ) {M_sup : ℝ}
    (hw0 : 0 ≤ w 0) (hM : 0 ≤ M_sup)
    (hw_nn : ∀ j < m, 0 ≤ w j)
    (hw_anti : ∀ j, j + 1 < m → w (j + 1) ≤ w j)
    (hpart : ∀ j < m, |∑ i ∈ Finset.range (j + 1), a i| ≤ M_sup) :
    |∑ j ∈ Finset.range m, w j * a j| ≤ w 0 * M_sup := by
  rcases m with _ | n
  · simp only [Finset.range_zero, Finset.sum_empty, abs_zero]
    exact mul_nonneg hw0 hM
  · rw [abel_telescoping_sum_range w a n]
    have hwn_nn : 0 ≤ w n := hw_nn n (Nat.lt_succ_self n)
    have hSn : |∑ i ∈ Finset.range (n + 1), a i| ≤ M_sup := hpart n (Nat.lt_succ_self n)
    calc
      |w n * (∑ i ∈ Finset.range (n + 1), a i) +
          ∑ j ∈ Finset.range n,
            (w j - w (j + 1)) * (∑ i ∈ Finset.range (j + 1), a i)|
          ≤ |w n * (∑ i ∈ Finset.range (n + 1), a i)| +
              |∑ j ∈ Finset.range n,
                (w j - w (j + 1)) * (∑ i ∈ Finset.range (j + 1), a i)| :=
            abs_add_le _ _
      _ ≤ w n * M_sup +
            ∑ j ∈ Finset.range n, (w j - w (j + 1)) * M_sup := by
            refine add_le_add ?_ ?_
            · rw [abs_mul, abs_of_nonneg hwn_nn]
              exact mul_le_mul_of_nonneg_left hSn hwn_nn
            · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
              have hj_lt : j < n := Finset.mem_range.mp hj
              have hdiff_nn : 0 ≤ w j - w (j + 1) := by
                have := hw_anti j (by omega)
                linarith
              rw [abs_mul, abs_of_nonneg hdiff_nn]
              exact mul_le_mul_of_nonneg_left (hpart j (by omega)) hdiff_nn
      _ = (w n + ∑ j ∈ Finset.range n, (w j - w (j + 1))) * M_sup := by
            rw [← Finset.sum_mul, ← add_mul]
      _ = w 0 * M_sup := by rw [abel_weight_telescoping w n]

/-- **Subset-of-`Ioc A B` Monotone Abel Partial-Summation Bound**:
For any subset `T ⊆ Finset.Ioc A B`, any function `w : ℕ → ℝ` that is non-negative and antitone on
`[A + 1, B]` (`0 ≤ w (A + 1)`), and `0 ≤ M_sup`, if every truncated partial sum
`|∑_{k ∈ T.filter (· ≤ K)} a k| ≤ M_sup` for `K ∈ (A, B]`, then
`|∑_{k ∈ T} w k * a k| ≤ w (A + 1) * M_sup`. -/
theorem abs_sum_subset_Ioc_antitone_mul_le
    {A B : ℕ} (T : Finset ℕ) (hT : T ⊆ Finset.Ioc A B)
    (w a : ℕ → ℝ) {M_sup : ℝ}
    (hwA : 0 ≤ w (A + 1)) (hM : 0 ≤ M_sup)
    (hw_nn : ∀ k ∈ Finset.Ioc A B, 0 ≤ w k)
    (hw_anti : ∀ k, A < k → k + 1 ≤ B → w (k + 1) ≤ w k)
    (hpart : ∀ K ∈ Finset.Ioc A B, |∑ k ∈ T.filter (· ≤ K), a k| ≤ M_sup) :
    |∑ k ∈ T, w k * a k| ≤ w (A + 1) * M_sup := by
  let m := B - A
  let w' : ℕ → ℝ := fun j => w (A + 1 + j)
  let a' : ℕ → ℝ := fun j => if A + 1 + j ∈ T then a (A + 1 + j) else 0
  have hbij_full : (∑ k ∈ T, w k * a k) = ∑ j ∈ Finset.range m, w' j * a' j := by
    have hT_eq : T = (Finset.Ioc A B).filter (fun k => k ∈ T) := by
      ext k
      simp only [Finset.mem_filter]
      exact ⟨fun hk => ⟨hT hk, hk⟩, fun h => h.2⟩
    have hIoc_eq : Finset.Ioc A B = (Finset.range m).image (fun j => A + 1 + j) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hAk, hkB⟩
        refine ⟨k - (A + 1), by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    have hinj : Function.Injective (fun j : ℕ => A + 1 + j) := fun j₁ j₂ h => by
      dsimp at h; omega
    conv_lhs => rw [hT_eq]
    rw [Finset.sum_filter, hIoc_eq, Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [w', a']
    by_cases hmem : A + 1 + j ∈ T <;> simp [hmem]
  have hbij_part : ∀ j < m,
      (∑ i ∈ Finset.range (j + 1), a' i) = ∑ k ∈ T.filter (· ≤ A + 1 + j), a k := by
    intro j hj
    have hT_sub : T.filter (· ≤ A + 1 + j) =
        (Finset.Ioc A (A + 1 + j)).filter (fun k => k ∈ T) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨hkT, hkle⟩
        have hkIoc := Finset.mem_Ioc.mp (hT hkT)
        exact ⟨⟨hkIoc.1, hkle⟩, hkT⟩
      · rintro ⟨⟨_, hkle⟩, hkT⟩
        exact ⟨hkT, hkle⟩
    have hIoc_j : Finset.Ioc A (A + 1 + j) =
        (Finset.range (j + 1)).image (fun i => A + 1 + i) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hAk, hkle⟩
        refine ⟨k - (A + 1), by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    have hinj : Function.Injective (fun i : ℕ => A + 1 + i) := fun i₁ i₂ h => by
      dsimp at h; omega
    rw [hT_sub, Finset.sum_filter, hIoc_j, Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
  rw [hbij_full]
  have hw'0 : w' 0 = w (A + 1) := by dsimp [w']
  rw [← hw'0]
  refine abs_sum_range_antitone_mul_le m w' a' (by rw [hw'0]; exact hwA) hM ?_ ?_ ?_
  · intro j hj
    exact hw_nn (A + 1 + j) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
  · intro j hj
    dsimp [w']
    rw [show A + 1 + (j + 1) = (A + 1 + j) + 1 by omega]
    exact hw_anti (A + 1 + j) (by omega) (by omega)
  · intro j hj
    rw [hbij_part j hj]
    exact hpart (A + 1 + j) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)

/-! ### Part 2: Exact CRT Bijection `typeISlice D N d e ↔ apIoc` -/

/-- Unique residue class `r ≡ 2 * e⁻¹ (mod d)` (`r < d`) solving `e * k ≡ 2 (mod d)`. -/
def typeIResidue (d e : ℕ) : ℕ :=
  if h : 1 ≤ d ∧ Nat.Coprime e d then
    letI : NeZero d := ⟨by omega⟩
    (((↑(ZMod.unitOfCoprime e h.2)⁻¹ : ZMod d) * (2 : ZMod d))).val
  else 0

/-- Arithmetic progression `{k ∈ Ioc A B | k % d = r}`. -/
def apIoc (A B d r : ℕ) : Finset ℕ :=
  (Finset.Ioc A B).filter (fun k => k % d = r)

/-- **Exact Congruence Equivalence `d ∣ (e * k - 2) ↔ k % d = typeIResidue d e`**:
For `1 ≤ d`, `Coprime d e`, and `2 ≤ e * k`, `d` divides `e * k - 2` if and only if
`k % d = typeIResidue d e`. -/
theorem dvd_mul_sub_two_iff_typeIResidue {d e : ℕ} (k : ℕ)
    (hd : 1 ≤ d) (hcop : Nat.Coprime d e) (hek2 : 2 ≤ e * k) :
    d ∣ (e * k - 2) ↔ k % d = typeIResidue d e := by
  have : NeZero d := ⟨by omega⟩
  have hcop_ed : Nat.Coprime e d := hcop.symm
  unfold typeIResidue
  split_ifs with h
  · rw [← ZMod.natCast_eq_zero_iff]
    let ue : (ZMod d)ˣ := ZMod.unitOfCoprime e h.2
    have hue : (ue : ZMod d) = (e : ZMod d) := ZMod.coe_unitOfCoprime e h.2
    have hcast : ((e * k - 2 : ℕ) : ZMod d) = (ue : ZMod d) * (k : ZMod d) - 2 := by
      have hadd : (e * k - 2) + 2 = e * k := Nat.sub_add_cancel hek2
      have hc1 : (((e * k - 2) + 2 : ℕ) : ZMod d) = ((e * k : ℕ) : ZMod d) :=
        congrArg Nat.cast hadd
      push_cast at hc1 ⊢
      rw [← hue] at hc1
      linear_combination hc1
    rw [hcast]
    constructor
    · intro hz
      have hk_eq : (k : ZMod d) = (↑ue⁻¹ : ZMod d) * (2 : ZMod d) := by
        calc
          (k : ZMod d) = (↑ue⁻¹ : ZMod d) * ((ue : ZMod d) * (k : ZMod d)) := by
            rw [← mul_assoc]; simp
          _ = (↑ue⁻¹ : ZMod d) * (2 : ZMod d) := by
            congr 1; linear_combination hz
      have hval := congrArg ZMod.val hk_eq
      rwa [ZMod.val_natCast] at hval
    · intro hk_mod
      have hk_eq : (k : ZMod d) = (↑ue⁻¹ : ZMod d) * (2 : ZMod d) := by
        apply ZMod.val_injective d
        rwa [ZMod.val_natCast]
      rw [hk_eq, ← mul_assoc]
      simp
  · exact absurd ⟨hd, hcop_ed⟩ h

private lemma div_lt_iff_lt_mul' {X e k : ℕ} (he0 : 0 < e) :
    X / e < k ↔ X < e * k := by
  rw [← not_le, ← not_le, Nat.le_div_iff_mul_le he0, Nat.mul_comm]

private lemma le_div_iff_mul_le' {X e k : ℕ} (he0 : 0 < e) :
    k ≤ X / e ↔ e * k ≤ X := by
  rw [Nat.le_div_iff_mul_le he0, Nat.mul_comm]

/-- **Exact Order-Preserving CRT Bijection `typeISlice D N d e = (apIoc ...).image (e * · - 2)`**:
For `1 ≤ D`, `1 ≤ d`, `1 ≤ e`, and `Coprime d e`, `k ↦ e * k - 2` maps
`apIoc ((D + 2) / e) ((N + 2) / e) d (typeIResidue d e)` bijectively onto `typeISlice D N d e`. -/
theorem typeISlice_eq_image_apIoc
    {D d e : ℕ} (hD : 1 ≤ D) (hd : 1 ≤ d) (he : 1 ≤ e) (hcop : Nat.Coprime d e) (N : ℕ) :
    typeISlice D N d e =
      (apIoc ((D + 2) / e) ((N + 2) / e) d (typeIResidue d e)).image (fun k => e * k - 2) := by
  have he0 : 0 < e := he
  ext n
  simp only [typeISlice, apIoc, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hDn, hnN⟩, hdn, hen⟩
    let k := (n + 2) / e
    have hek : e * k = n + 2 := Nat.mul_div_cancel' hen
    have hk_gt : (D + 2) / e < k := (div_lt_iff_lt_mul' he0).mpr (by omega)
    have hk_le : k ≤ (N + 2) / e := (le_div_iff_mul_le' he0).mpr (by omega)
    have hek2 : 2 ≤ e * k := by omega
    have hmod : k % d = typeIResidue d e :=
      (dvd_mul_sub_two_iff_typeIResidue k hd hcop hek2).mp (by rwa [hek, Nat.add_sub_cancel])
    exact ⟨k, ⟨⟨hk_gt, hk_le⟩, hmod⟩, by omega⟩
  · rintro ⟨k, ⟨⟨hk_gt, hk_le⟩, hmod⟩, rfl⟩
    have hek_gt : D + 2 < e * k := (div_lt_iff_lt_mul' he0).mp hk_gt
    have hek_le : e * k ≤ N + 2 := (le_div_iff_mul_le' he0).mp hk_le
    have hek2 : 2 ≤ e * k := by omega
    have hdn : d ∣ (e * k - 2) :=
      (dvd_mul_sub_two_iff_typeIResidue k hd hcop hek2).mpr hmod
    have hen : e ∣ (e * k - 2 + 2) := by
      rw [Nat.sub_add_cancel hek2]
      exact dvd_mul_right e k
    exact ⟨⟨by omega, by omega⟩, hdn, hen⟩

/-- **Exact Reindexing of `typeISlice D N d e` Sums to Single-Variable `apIoc` Sums**:
Under `n = e * k - 2`, `(n + 2) / e = k` identically. -/
theorem sum_typeISlice_eq_sum_apIoc
    {D d e : ℕ} (hD : 1 ≤ D) (hd : 1 ≤ d) (he : 1 ≤ e) (hcop : Nat.Coprime d e)
    (N : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ n ∈ typeISlice D N d e, g n ((n + 2) / e)) =
      ∑ k ∈ apIoc ((D + 2) / e) ((N + 2) / e) d (typeIResidue d e), g (e * k - 2) k := by
  have he0 : 0 < e := he
  rw [typeISlice_eq_image_apIoc hD hd he hcop N]
  have hinj : Set.InjOn (fun k : ℕ => e * k - 2)
      (apIoc ((D + 2) / e) ((N + 2) / e) d (typeIResidue d e) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have h1_gt : (D + 2) / e < k₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk₁).1).1
    have h2_gt : (D + 2) / e < k₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk₂).1).1
    have hek1 : D + 2 < e * k₁ := (div_lt_iff_lt_mul' he0).mp h1_gt
    have hek2 : D + 2 < e * k₂ := (div_lt_iff_lt_mul' he0).mp h2_gt
    dsimp at heq
    have hmul_eq : e * k₁ = e * k₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left he0 hmul_eq
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_gt : (D + 2) / e < k := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).1
  have hek_gt : D + 2 < e * k := (div_lt_iff_lt_mul' he0).mp hk_gt
  have hcancel : (e * k - 2 + 2) / e = k := by
    rw [Nat.sub_add_cancel (by omega : 2 ≤ e * k), Nat.mul_div_right k he0]
  rw [hcancel]

/-! ### Part 3: Unweighted Bombieri–Vinogradov Reduction for Type-I Vaughan Slices -/

/-- **Unconditional Elimination of `1 / log n` on Type-I Vaughan Progression Slices**:
For `2 ≤ D`, `1 ≤ d`, `1 ≤ e`, `Coprime d e`, and `0 ≤ M_sup`, if every unweighted progression
partial sum `|∑_{k ∈ apIoc ((D+2)/e) K d (typeIResidue d e)} λ(k)| ≤ M_sup` for
`K ∈ ((D+2)/e, (N+2)/e]`, then the `1 / log n`-weighted Type-I slice sum is bounded by
`(|vaughanUnifiedTypeIConst V₀ d| + |vaughanUnifiedTypeILog U₀ V₀ d| / log D) * M_sup`. -/
theorem abs_sum_typeISlice_weighted_liouville_le_unweighted_ap
    {D d e : ℕ} (hD : 2 ≤ D) (hd : 1 ≤ d) (he : 1 ≤ e) (hcop : Nat.Coprime d e)
    (U₀ V₀ N : ℕ) {M_sup : ℝ} (hM : 0 ≤ M_sup)
    (hap : ∀ K ∈ Finset.Ioc ((D + 2) / e) ((N + 2) / e),
      |∑ k ∈ apIoc ((D + 2) / e) K d (typeIResidue d e), (liouvilleSign k : ℝ)| ≤ M_sup) :
    |∑ n ∈ typeISlice D N d e,
      (vaughanUnifiedTypeIConst V₀ d + vaughanUnifiedTypeILog U₀ V₀ d / Real.log (n : ℝ)) *
        (liouvilleSign ((n + 2) / e) : ℝ)| ≤
      (|vaughanUnifiedTypeIConst V₀ d| +
        |vaughanUnifiedTypeILog U₀ V₀ d| / Real.log (D : ℝ)) * M_sup := by
  have hD1 : 1 ≤ D := by omega
  have he0 : 0 < e := he
  let A := (D + 2) / e
  let B := (N + 2) / e
  let r := typeIResidue d e
  -- Reindex onto apIoc A B d r:
  have hreindex := sum_typeISlice_eq_sum_apIoc hD1 hd he hcop N
    (fun n k => (vaughanUnifiedTypeIConst V₀ d +
      vaughanUnifiedTypeILog U₀ V₀ d / Real.log (n : ℝ)) * (liouvilleSign k : ℝ))
  rw [hreindex]
  -- Split into constant part + (1 / log(e * k - 2)) part:
  have hsplit :
      (∑ k ∈ apIoc A B d r,
        (vaughanUnifiedTypeIConst V₀ d +
          vaughanUnifiedTypeILog U₀ V₀ d / Real.log ((e * k - 2 : ℕ) : ℝ)) *
          (liouvilleSign k : ℝ)) =
      vaughanUnifiedTypeIConst V₀ d *
        (∑ k ∈ apIoc A B d r, (liouvilleSign k : ℝ)) +
      vaughanUnifiedTypeILog U₀ V₀ d *
        (∑ k ∈ apIoc A B d r,
          (1 / Real.log ((e * k - 2 : ℕ) : ℝ)) * (liouvilleSign k : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit]
  have hlogD_pos : 0 < Real.log (D : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  -- Helper: for any k > A, e * k - 2 > D ≥ 2:
  have hek_gt_D : ∀ {k : ℕ}, A < k → D < e * k - 2 := by
    intro k hk
    have hek : D + 2 < e * k := (div_lt_iff_lt_mul' he0).mp hk
    omega
  -- Part 1: Constant sum bound:
  have hpart_const : |∑ k ∈ apIoc A B d r, (liouvilleSign k : ℝ)| ≤ M_sup := by
    by_cases hAB : A < B
    · exact hap B (Finset.mem_Ioc.mpr ⟨hAB, le_refl B⟩)
    · have hemp : apIoc A B d r = ∅ := by
        ext k
        simp only [apIoc, Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sum_empty, abs_zero]
      exact hM
  -- Part 2: Abel partial summation bound on 1 / log(e * k - 2):
  let w : ℕ → ℝ := fun k => 1 / Real.log ((e * k - 2 : ℕ) : ℝ)
  have hwA1_gt_D : D < e * (A + 1) - 2 := hek_gt_D (Nat.lt_succ_self A)
  have hwA1_log_pos : 0 < Real.log ((e * (A + 1) - 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < e * (A + 1) - 2 by omega))
  have hwA1_nn : 0 ≤ w (A + 1) := div_nonneg zero_le_one hwA1_log_pos.le
  have hwA1_le : w (A + 1) ≤ 1 / Real.log (D : ℝ) := by
    dsimp [w]
    refine one_div_le_one_div_of_le hlogD_pos ?_
    exact Real.log_le_log (by exact_mod_cast (show 0 < D by omega))
      (by exact_mod_cast hwA1_gt_D.le)
  have hsub_ioc : apIoc A B d r ⊆ Finset.Ioc A B := Finset.filter_subset _ _
  have habel := abs_sum_subset_Ioc_antitone_mul_le (apIoc A B d r) hsub_ioc w
    (fun k => (liouvilleSign k : ℝ)) hwA1_nn hM
    (fun k hk => by
      have hgt := hek_gt_D (Finset.mem_Ioc.mp hk).1
      have hlp : 0 < Real.log ((e * k - 2 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < e * k - 2 by omega))
      exact div_nonneg zero_le_one hlp.le)
    (fun k hk _ => by
      have hgt_k := hek_gt_D hk
      have hlp_k : 0 < Real.log ((e * k - 2 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < e * k - 2 by omega))
      have hle_ek : e * k - 2 ≤ e * (k + 1) - 2 := by
        have : e * k ≤ e * (k + 1) := Nat.mul_le_mul_left e (Nat.le_succ k)
        omega
      dsimp [w]
      exact one_div_le_one_div_of_le hlp_k
        (Real.log_le_log (by exact_mod_cast (show 0 < e * k - 2 by omega))
          (by exact_mod_cast hle_ek)))
    (fun K hK => by
      have hfilt_eq : (apIoc A B d r).filter (· ≤ K) = apIoc A K d r := by
        have hKB : K ≤ B := (Finset.mem_Ioc.mp hK).2
        ext k
        simp only [apIoc, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨⟨hAk, _⟩, hkr⟩, hkK⟩
          exact ⟨⟨hAk, hkK⟩, hkr⟩
        · rintro ⟨⟨hAk, hkK⟩, hkr⟩
          exact ⟨⟨⟨hAk, hkK.trans hKB⟩, hkr⟩, hkK⟩
      rw [hfilt_eq]
      exact hap K hK)
  have hpart_log :
      |∑ k ∈ apIoc A B d r, w k * (liouvilleSign k : ℝ)| ≤
        (1 / Real.log (D : ℝ)) * M_sup :=
    habel.trans (mul_le_mul_of_nonneg_right hwA1_le hM)
  calc
    |vaughanUnifiedTypeIConst V₀ d * (∑ k ∈ apIoc A B d r, (liouvilleSign k : ℝ)) +
        vaughanUnifiedTypeILog U₀ V₀ d *
          (∑ k ∈ apIoc A B d r, w k * (liouvilleSign k : ℝ))|
        ≤ |vaughanUnifiedTypeIConst V₀ d * (∑ k ∈ apIoc A B d r, (liouvilleSign k : ℝ))| +
            |vaughanUnifiedTypeILog U₀ V₀ d *
              (∑ k ∈ apIoc A B d r, w k * (liouvilleSign k : ℝ))| :=
          abs_add_le _ _
    _ = |vaughanUnifiedTypeIConst V₀ d| * |∑ k ∈ apIoc A B d r, (liouvilleSign k : ℝ)| +
          |vaughanUnifiedTypeILog U₀ V₀ d| *
            |∑ k ∈ apIoc A B d r, w k * (liouvilleSign k : ℝ)| := by
          rw [abs_mul, abs_mul]
    _ ≤ |vaughanUnifiedTypeIConst V₀ d| * M_sup +
          |vaughanUnifiedTypeILog U₀ V₀ d| * ((1 / Real.log (D : ℝ)) * M_sup) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hpart_const (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hpart_log (abs_nonneg _))
    _ = (|vaughanUnifiedTypeIConst V₀ d| +
          |vaughanUnifiedTypeILog U₀ V₀ d| / Real.log (D : ℝ)) * M_sup := by ring

/-- **Global Unweighted Progression-Sum Bound on Vaughan's Sifted Type-I Contribution**:
Bounds the entire Type-I sifted sum across `e ∈ E_supp` (`e % 2 = 1`) and coprime
`d ∈ [1, U₀ * V₀]` solely in terms of unweighted progression partial-sum bounds `M_sup e d`. -/
theorem abs_sum_unifiedTypeI_oddSieveWeight_le_unweighted_ap
    {D : ℕ} (hD : 2 ≤ D) (U₀ V₀ N : ℕ) (E_supp : Finset ℕ)
    (hodd : ∀ e ∈ E_supp, e % 2 = 1) (ρ : ℕ → ℝ) (M_sup : ℕ → ℕ → ℝ)
    (hM_nn : ∀ e ∈ E_supp, ∀ d ∈ (Finset.Icc 1 (U₀ * V₀)).filter (fun d => Nat.Coprime d e),
      0 ≤ M_sup e d)
    (hap : ∀ e ∈ E_supp, ∀ d ∈ (Finset.Icc 1 (U₀ * V₀)).filter (fun d => Nat.Coprime d e),
      ∀ K ∈ Finset.Ioc ((D + 2) / e) ((N + 2) / e),
        |∑ k ∈ apIoc ((D + 2) / e) K d (typeIResidue d e), (liouvilleSign k : ℝ)| ≤ M_sup e d) :
    |∑ n ∈ Finset.Ioc D N,
      (∑ d ∈ Finset.Icc 1 (U₀ * V₀),
        if d ∣ n then
          vaughanUnifiedTypeIConst V₀ d + vaughanUnifiedTypeILog U₀ V₀ d / Real.log (n : ℝ)
        else 0) *
      oddSieveWeight E_supp ρ (n + 2) * (liouvilleSign (n + 2) : ℝ)| ≤
    ∑ e ∈ E_supp, |ρ e| *
      ∑ d ∈ (Finset.Icc 1 (U₀ * V₀)).filter (fun d => Nat.Coprime d e),
        (|vaughanUnifiedTypeIConst V₀ d| +
          |vaughanUnifiedTypeILog U₀ V₀ d| / Real.log (D : ℝ)) * M_sup e d := by
  rw [sum_unifiedTypeI_oddSieveWeight_eq_coprime_slices U₀ V₀ D N E_supp hodd ρ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
  have he_odd : e % 2 = 1 := hodd e he
  have he1 : 1 ≤ e := by omega
  rw [abs_mul, abs_mul, abs_liouvilleSign_cast, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (ρ e))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  have hcop : Nat.Coprime d e := (Finset.mem_filter.mp hd).2
  exact abs_sum_typeISlice_weighted_liouville_le_unweighted_ap hD hd1 he1 hcop U₀ V₀ N
    (hM_nn e he d hd) (hap e he d hd)

end TruthMines.TwinPrimeParityBarrier
