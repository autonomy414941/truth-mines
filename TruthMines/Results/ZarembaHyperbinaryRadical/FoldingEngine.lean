module

public import TruthMines.Results.ZarembaHyperbinaryRadical.ContinuedFractionBridge


set_option autoImplicit false

/-!
# Continued-Fraction Folding Engine and Dyadic Tower Invariance

This module formalizes the generalized Niederreiter–Shallit–Dubno–Shulga `z`-folding operator
`foldWord z w` (`z ≥ 1`), proves the exact continuant quadratic identity
`cfDen (foldWord z w) = z * (cfDen w) ^ 2`, establishes invariance of the foldable boundary class
`IsFoldableCF M` under all multipliers `1 ≤ z ≤ M + 1`, and lifts folding to arbitrary dyadic
towers `foldTower ds w` realizing `dyadicTowerVal ds (cfDen w)`.
-/

@[expose] public section

namespace TruthMines.Results.ZarembaHyperbinaryRadical

/-- Split a nonempty list into its initial prefix and final element. -/
def splitLast : List ℕ → List ℕ × ℕ
  | [] => ([], 0)
  | [x] => ([], x)
  | x :: y :: zs =>
    let p := splitLast (y :: zs)
    (x :: p.1, p.2)

theorem splitLast_spec {w : List ℕ} (hne : w ≠ []) :
    w = (splitLast w).1 ++ [(splitLast w).2] ∧ (splitLast w).2 = w.getLastD 0 := by
  match w with
  | [] => contradiction
  | [x] => simp [splitLast, List.getLastD]
  | x :: y :: zs =>
    have ⟨h1, h2⟩ := splitLast_spec (w := y :: zs) (List.cons_ne_nil y zs)
    refine ⟨?_, ?_⟩
    · simp only [splitLast, List.cons_append]
      exact congrArg (x :: ·) h1
    · simpa [splitLast, List.getLastD] using h2

theorem splitLast_fst_subset {w : List ℕ} :
    ∀ c ∈ (splitLast w).1, c ∈ w := by
  match w with
  | [] => simp [splitLast]
  | [x] => simp [splitLast]
  | x :: y :: zs =>
    intro c hc
    simp only [splitLast, List.mem_cons] at hc
    rcases hc with rfl | hrest
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem x (splitLast_fst_subset c hrest)

theorem splitLast_of_two_le_length {w : List ℕ} (hlen : 2 ≤ w.length) :
    ∃ init' : List ℕ, (splitLast w).1 = w.headD 0 :: init' := by
  match w with
  | [] => simp at hlen
  | [_] => simp at hlen
  | x :: y :: zs =>
    exact ⟨(splitLast (y :: zs)).1, rfl⟩

theorem getLastD_append_singleton (u : List ℕ) (x d : ℕ) :
    (u ++ [x]).getLastD d = x := by
  induction u generalizing d with
  | nil => rfl
  | cons a as ih =>
    rw [List.cons_append, List.getLastD_cons]
    exact ih a

/-- The `z`-fold of a continued-fraction word `w = init ++ [last]`:
* for `z = 1`: `init ++ [last + 1, last - 1] ++ init.reverse`;
* for `z ≥ 2`: `w ++ [z - 1, 1, last - 1] ++ init.reverse`. -/
def foldWord (z : ℕ) (w : List ℕ) : List ℕ :=
  let p := splitLast w
  if z = 1 then
    p.1 ++ [p.2 + 1, p.2 - 1] ++ p.1.reverse
  else
    w ++ [z - 1, 1, p.2 - 1] ++ p.1.reverse

private def bridgeCore (z : ℤ) : Mat2 := ⟨z, -1, 1, 0⟩

private theorem mat2_quadratic_fold (M : Mat2) (z : ℤ) :
    ((M.mul (bridgeCore z)).mul M.transpose).a = z * M.a ^ 2 := by
  simp [bridgeCore, Mat2.mul, Mat2.transpose]
  ring

private theorem bridge_one_identity (l : ℤ) :
    (elemMat (l + 1)).mul (elemMat (l - 1)) =
      (elemMat l).mul ((bridgeCore 1).mul (elemMat l)) := by
  ext <;> simp [elemMat, bridgeCore, Mat2.mul] <;> ring

private theorem bridge_ge_two_identity (z l : ℤ) :
    (elemMat (z - 1)).mul ((elemMat 1).mul (elemMat (l - 1))) =
      (bridgeCore z).mul (elemMat l) := by
  ext <;> simp [elemMat, bridgeCore, Mat2.mul]
  ring

theorem foldWord_pos_entries {z : ℕ} {w : List ℕ}
    (hz : 1 ≤ z) (hne : w ≠ []) (hpos : ∀ c ∈ w, 1 ≤ c) (hlast : 2 ≤ w.getLastD 0) :
    ∀ c ∈ foldWord z w, 1 ≤ c := by
  have ⟨_, hlast_eq⟩ := splitLast_spec hne
  intro c hc
  unfold foldWord at hc
  by_cases hz1 : z = 1
  · simp only [hz1, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_reverse] at hc
    rcases hc with (hinit | (rfl | rfl)) | hrev
    · exact hpos c (splitLast_fst_subset c hinit)
    · omega
    · omega
    · exact hpos c (splitLast_fst_subset c hrev)
  · simp only [hz1, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_reverse] at hc
    rcases hc with (hw | (rfl | rfl | rfl)) | hrev
    · exact hpos c hw
    · omega
    · omega
    · omega
    · exact hpos c (splitLast_fst_subset c hrev)

/-- Exact continuant denominator identity for `z`-folding (`z ≥ 1`):
`cfDen (foldWord z w) = z * (cfDen w) ^ 2`. -/
theorem cfDen_foldWord {z : ℕ} {w : List ℕ}
    (hz : 1 ≤ z) (hne : w ≠ []) (hpos : ∀ c ∈ w, 1 ≤ c) (hlast : 2 ≤ w.getLastD 0) :
    cfDen (foldWord z w) = z * (cfDen w) ^ 2 := by
  have ⟨hw_split, hlast_eq⟩ := splitLast_spec hne
  set init := (splitLast w).1
  set last := (splitLast w).2
  have hlast2 : 2 ≤ last := by omega
  have hfpos : ∀ c ∈ foldWord z w, 1 ≤ c := foldWord_pos_entries hz hne hpos hlast
  suffices h_int : ((cfDen (foldWord z w) : ℕ) : ℤ) = ((z * (cfDen w) ^ 2 : ℕ) : ℤ) by
    exact_mod_cast h_int
  rw [cfDen_coe_of_pos hfpos, Nat.cast_mul, Nat.cast_pow, cfDen_coe_of_pos hpos]
  have hw_mat : wordMat w = (wordMat init).mul (elemMat (last : ℤ)) := by
    conv_lhs => rw [hw_split]
    simp [wordMat_append]
  have hw_tr : (wordMat w).transpose = (elemMat (last : ℤ)).mul (wordMat init).transpose := by
    rw [hw_mat, Mat2.transpose_mul, elemMat_transpose]
  by_cases hz1 : z = 1
  · subst hz1
    have hfold : foldWord 1 w = init ++ [last + 1, last - 1] ++ init.reverse := by
      simp [foldWord, init, last]
    rw [hfold]
    simp only [wordMat_append, wordMat_cons, wordMat_nil, Mat2.mul_one, wordMat_reverse]
    have hcast_p : ((last + 1 : ℕ) : ℤ) = (last : ℤ) + 1 := by push_cast; ring
    have hcast_m : ((last - 1 : ℕ) : ℤ) = (last : ℤ) - 1 := by omega
    rw [hcast_p, hcast_m, bridge_one_identity (last : ℤ)]
    have hlhs :
        (((wordMat init).mul
          ((elemMat (last : ℤ)).mul ((bridgeCore 1).mul (elemMat (last : ℤ))))).mul
            (wordMat init).transpose) =
          ((wordMat w).mul (bridgeCore 1)).mul (wordMat w).transpose := by
      rw [hw_tr, hw_mat]
      simp [Mat2.mul_assoc]
    rw [hlhs, mat2_quadratic_fold]
    norm_num
  · have hz2 : 2 ≤ z := by omega
    have hfold : foldWord z w = w ++ [z - 1, 1, last - 1] ++ init.reverse := by
      simp [foldWord, hz1, init, last]
    rw [hfold]
    simp only [wordMat_append, wordMat_cons, wordMat_nil, Mat2.mul_one, wordMat_reverse]
    have hcast_z : ((z - 1 : ℕ) : ℤ) = (z : ℤ) - 1 := by omega
    have hcast_l : ((last - 1 : ℕ) : ℤ) = (last : ℤ) - 1 := by omega
    have hcast_1 : ((1 : ℕ) : ℤ) = 1 := rfl
    rw [hcast_z, hcast_1, hcast_l]
    have hbridge :
        ((wordMat w).mul
          ((elemMat ((z : ℤ) - 1)).mul ((elemMat 1).mul (elemMat ((last : ℤ) - 1))))).mul
            (wordMat init).transpose =
          ((wordMat w).mul (bridgeCore (z : ℤ))).mul (wordMat w).transpose := by
      rw [bridge_ge_two_identity (z : ℤ) (last : ℤ), hw_tr]
      simp [Mat2.mul_assoc]
    rw [hbridge, mat2_quadratic_fold]

/-- **Invariance of `IsFoldableCF M` under `z`-folding**: for every `w ∈ S₁(M)` and every
multiplier `1 ≤ z ≤ M + 1`, `foldWord z w ∈ S₁(M)`. -/
theorem IsFoldableCF.foldWord {M z : ℕ} {w : List ℕ}
    (hf : IsFoldableCF M w) (hz1 : 1 ≤ z) (hzM : z ≤ M + 1) :
    IsFoldableCF M (TruthMines.Results.ZarembaHyperbinaryRadical.foldWord z w) := by
  rcases hf with ⟨hlen, hmem, hh1, hh2, hl1, hl2⟩
  have hM3 : 3 ≤ M := by omega
  have hne : w ≠ [] := by
    intro hnil; subst hnil; simp at hlen
  obtain ⟨init', hinit⟩ := splitLast_of_two_le_length hlen
  have ⟨hw_split, hlast_eq⟩ := splitLast_spec hne
  set last := (splitLast w).2
  have hlast_lo : 2 ≤ last := by omega
  have hlast_hi : last + 1 ≤ M := by omega
  have hrev_eq : (splitLast w).1.reverse = init'.reverse ++ [w.headD 0] := by
    rw [hinit]; simp
  by_cases hz_one : z = 1
  · subst hz_one
    have hfw : TruthMines.Results.ZarembaHyperbinaryRadical.foldWord 1 w =
        (w.headD 0 :: init') ++ [last + 1, last - 1] ++ (init'.reverse ++ [w.headD 0]) := by
      simp only [TruthMines.Results.ZarembaHyperbinaryRadical.foldWord, ↓reduceIte]
      rw [← hrev_eq, ← hinit]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfw]; simp; omega
    · intro c hc
      rw [hfw] at hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_reverse] at hc
      rcases hc with ((rfl | hinit_c) | (rfl | rfl)) | (hrev_c | rfl)
      · exact ⟨by omega, by omega⟩
      · exact hmem c (splitLast_fst_subset c (by rw [hinit]; exact List.mem_cons_of_mem _ hinit_c))
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact hmem c (splitLast_fst_subset c (by rw [hinit]; exact List.mem_cons_of_mem _ hrev_c))
      · exact ⟨by omega, by omega⟩
    · rw [hfw]; simpa using hh1
    · rw [hfw]; simpa using hh2
    · have hlast_fw : (TruthMines.Results.ZarembaHyperbinaryRadical.foldWord 1 w).getLastD 0 = w.headD 0 := by
        rw [hfw, ← List.append_assoc, getLastD_append_singleton]
      rw [hlast_fw]; exact hh1
    · have hlast_fw : (TruthMines.Results.ZarembaHyperbinaryRadical.foldWord 1 w).getLastD 0 = w.headD 0 := by
        rw [hfw, ← List.append_assoc, getLastD_append_singleton]
      rw [hlast_fw]; exact hh2
  · have hz2 : 2 ≤ z := by omega
    have hw_head : ∃ wtail : List ℕ, w = w.headD 0 :: wtail := by
      cases w with
      | nil => contradiction
      | cons a as => exact ⟨as, rfl⟩
    obtain ⟨wtail, hwtail⟩ := hw_head
    have hfw : TruthMines.Results.ZarembaHyperbinaryRadical.foldWord z w =
        (w.headD 0 :: wtail) ++ [z - 1, 1, last - 1] ++ (init'.reverse ++ [w.headD 0]) := by
      simp only [TruthMines.Results.ZarembaHyperbinaryRadical.foldWord, hz_one, ↓reduceIte]
      rw [← hrev_eq, ← hwtail]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfw]; simp; omega
    · intro c hc
      rw [hfw] at hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_reverse] at hc
      rcases hc with (hw_c | (rfl | rfl | rfl)) | (hrev_c | rfl)
      · exact hmem c (by rw [hwtail]; exact List.mem_cons.mpr hw_c)
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact hmem c (splitLast_fst_subset c (by rw [hinit]; exact List.mem_cons_of_mem _ hrev_c))
      · exact ⟨by omega, by omega⟩
    · rw [hfw]; simpa using hh1
    · rw [hfw]; simpa using hh2
    · have hlast_fw : (TruthMines.Results.ZarembaHyperbinaryRadical.foldWord z w).getLastD 0 = w.headD 0 := by
        rw [hfw, ← List.append_assoc, getLastD_append_singleton]
      rw [hlast_fw]; exact hh1
    · have hlast_fw : (TruthMines.Results.ZarembaHyperbinaryRadical.foldWord z w).getLastD 0 = w.headD 0 := by
        rw [hfw, ← List.append_assoc, getLastD_append_singleton]
      rw [hlast_fw]; exact hh2

/-- Iterated folding of a seed word `w` along a dyadic multiplier list `ds = [d₀, …, d_{N-1}]`. -/
def foldTower : List ℕ → List ℕ → List ℕ
  | [], w => w
  | d :: ds, w => foldWord d (foldTower ds w)

theorem foldTower_foldable_and_den {M : ℕ} {ds : List ℕ} {w : List ℕ}
    (hf : IsFoldableCF M w) (hds : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ M + 1) :
    IsFoldableCF M (foldTower ds w) ∧
      cfDen (foldTower ds w) = dyadicTowerVal ds (cfDen w) := by
  induction ds with
  | nil => exact ⟨hf, rfl⟩
  | cons d ds ih =>
    have ⟨hd1, hdM⟩ := hds d (List.mem_cons_self ..)
    have ⟨hf_sub, hden_sub⟩ := ih (fun x hx => hds x (List.mem_cons_of_mem d hx))
    have hcan_sub := hf_sub.isCanonicalCF
    refine ⟨hf_sub.foldWord hd1 hdM, ?_⟩
    simp only [foldTower, dyadicTowerVal]
    rw [cfDen_foldWord hd1 hcan_sub.1 hcan_sub.2.1 hcan_sub.2.2, hden_sub]

/-- If `seed` has a foldable continued-fraction witness in `S₁(M)`, then every dyadic tower
`dyadicTowerVal ds seed` with multipliers `1 ≤ d ≤ M + 1` satisfies `ZarembaBounded q M` (and in
fact admits an `S₁(M)` witness). -/
theorem zarembaBounded_dyadicTower_of_foldableSeed {M seed : ℕ} {ds w : List ℕ}
    (hf : IsFoldableCF M w) (hseed : cfDen w = seed)
    (hds : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ M + 1) :
    ZarembaBounded (dyadicTowerVal ds seed) M := by
  have ⟨hf_tower, hden_tower⟩ := foldTower_foldable_and_den hf hds
  rw [hseed] at hden_tower
  exact zarembaBounded_of_foldableCF hf_tower hden_tower

/-- `N` unit folds (`ds = List.replicate N 1`) raise the seed denominator to the `2^N`-th power. -/
theorem dyadicTowerVal_replicate_one (N seed : ℕ) :
    dyadicTowerVal (List.replicate N 1) seed = seed ^ (2 ^ N) := by
  induction N with
  | zero => simp [dyadicTowerVal]
  | succ n ih =>
    simp only [List.replicate_succ, dyadicTowerVal, one_mul, ih]
    rw [← pow_mul, pow_succ]

end TruthMines.Results.ZarembaHyperbinaryRadical
