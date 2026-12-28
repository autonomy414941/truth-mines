module

public import TruthMines.Results.LonelyRunnerCodimensionThree.SubtorusSpectra
public import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false

/-!
# Self-Contained Four-Runner Theorem (`LRC(≤ 4)`) and Codimension-`≤ 3` Subtorus Loneliness Bound

Self-contained kernel-checked proof of the Cusick–Pomerance / Bienia–Goddyn–Gvozdjak–Sebő–Tarsi
four-runner Lonely Runner Theorem (`LRC(4)`) in the repeated/signed-speed form required by
higher-dimensional subtorus coalescing, together with general codimension-`d` rational
maximum-slope coalescing and the resulting codimension-`≤ 3` subtorus bound:

1. **`exists_mod5_shift_scale_three_reals`**: universal `20`-point mod-`5` shift-scale theorem:
   for any three real numbers `x₁, x₂, x₃ : ℝ` and any three integers/naturals `r₁, r₂, r₃` not
   divisible by `5`, there exist `m ∈ {1, 2, 3, 4}` and `ℓ ∈ {0, 1, 2, 3, 4}` such that
   `1 / 5 ≤ distInt (m * xᵢ + (ℓ * rᵢ) / 5)` for `i = 1, 2, 3`.
2. **`lonely_runner_four_nat` & `lonely_runner_le_four_distinct_abs`**: for every `m : ℕ` and
   every tuple `v : Fin m → ℤ` of nonzero integers taking at most `4` distinct absolute values,
   there exists `t : ℝ` such that `1 / 5 ≤ distInt (t * v i)` for all `i : Fin m`.
3. **`codim_le_d_coalescing` & `codim_le_three_loneliness_ge_fifth`**: for every `k ≤ n` with
   `0 < n ≤ k + 3` and every proper `k`-dimensional subtorus `U ⊆ (ℝ/ℤ)^n`,
   `1 / 5 ≤ subtorusMaxLoneliness U` and `subtorusCenterDist U ≤ 3 / 10`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionFour

open scoped BigOperators
open TruthMines.LonelyRunnerSpectralGap
open TruthMines.LonelyRunnerCodimensionThree

/-! ### Section 1: Universal `20`-Point Mod-`5` Shift-Scale Lemma -/

private lemma distInt_of_mem_Ico {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    distInt x = min x (1 - x) := by
  have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using h0, by simpa using h1⟩
  have hfr : Int.fract x = x := by rw [Int.fract, hfl]; simp
  unfold distInt
  rw [hfr]

private lemma fifth_le_distInt_div5_add_fract {M : ZMod 5}
    (hM : M = 1 ∨ M = 2 ∨ M = 3) {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) :
    (1 : ℝ) / 5 ≤ distInt (((M.val : ℝ) + f) / 5) := by
  have h1 : (1 : ZMod 5).val = 1 := rfl
  have h2 : (2 : ZMod 5).val = 2 := rfl
  have h3 : (3 : ZMod 5).val = 3 := rfl
  have hM_bounds : (1 : ℝ) ≤ (M.val : ℝ) ∧ (M.val : ℝ) ≤ 3 := by
    rcases hM with rfl | rfl | rfl <;> simp only [h1, h2, h3] <;> norm_num
  have hlo : 0 ≤ ((M.val : ℝ) + f) / 5 := by linarith
  have hhi : ((M.val : ℝ) + f) / 5 < 1 := by linarith
  rw [distInt_of_mem_Ico hlo hhi]
  exact le_min (by linarith) (by linarith)

private lemma distInt_mod5_decomp (x : ℝ) (m ℓ r : ℕ) :
    let y : ℝ := Int.fract x
    let q : ℤ := ⌊5 * y⌋
    let θ : ℝ := Int.fract (5 * y)
    let c : ℤ := ⌊(m : ℝ) * θ⌋
    let f : ℝ := Int.fract ((m : ℝ) * θ)
    let M : ZMod 5 := (m : ZMod 5) * (q : ZMod 5) + (ℓ : ZMod 5) * (r : ZMod 5) + (c : ZMod 5)
    distInt ((m : ℝ) * x + ((ℓ * r : ℕ) : ℝ) / 5) = distInt (((M.val : ℝ) + f) / 5) := by
  intro y q θ c f M
  have hx_eq : x = y + (⌊x⌋ : ℝ) := by
    dsimp [y]; linarith [Int.floor_add_fract x]
  have hy_eq : 5 * y = θ + (q : ℝ) := by
    dsimp [θ, q]; linarith [Int.floor_add_fract (5 * y)]
  have hθ_eq : (m : ℝ) * θ = f + (c : ℝ) := by
    dsimp [f, c]; linarith [Int.floor_add_fract ((m : ℝ) * θ)]
  let S : ℤ := (m : ℤ) * q + ((ℓ * r : ℕ) : ℤ) + c
  have hS_mod : (S % 5).toNat = M.val := by
    have hcast : (S : ZMod 5) = M := by
      dsimp [S, M]; push_cast; ring
    have hnn : 0 ≤ S % 5 := Int.emod_nonneg S (by norm_num)
    have hlt : S % 5 < 5 := Int.emod_lt_of_pos S (by norm_num)
    have hmodZ : (((S % 5).toNat : ℕ) : ZMod 5) = M := by
      have h1 : (((S % 5).toNat : ℕ) : ℤ) = S % 5 := Int.toNat_of_nonneg hnn
      have h2 : (((S % 5 : ℤ) : ZMod 5)) = (S : ZMod 5) := by
        simpa using ZMod.intCast_mod S 5
      calc (((S % 5).toNat : ℕ) : ZMod 5)
          = (((((S % 5).toNat : ℕ) : ℤ) : ZMod 5)) := (Int.cast_natCast _).symm
        _ = ((S % 5 : ℤ) : ZMod 5) := by rw [h1]
        _ = (S : ZMod 5) := h2
        _ = M := hcast
    have hval := congrArg ZMod.val hmodZ
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
  have hS_div : S = 5 * (S / 5) + (M.val : ℤ) := by
    have hnn : 0 ≤ S % 5 := Int.emod_nonneg S (by norm_num)
    have h1 : (M.val : ℤ) = S % 5 := by
      rw [← hS_mod, Int.toNat_of_nonneg hnn]
    omega
  have htotal : (m : ℝ) * x + ((ℓ * r : ℕ) : ℝ) / 5 =
      ((M.val : ℝ) + f) / 5 + (((m : ℤ) * ⌊x⌋ + S / 5 : ℤ) : ℝ) := by
    have hS_real : (S : ℝ) = 5 * ((S / 5 : ℤ) : ℝ) + (M.val : ℝ) := by
      exact_mod_cast hS_div
    have hS_def : (S : ℝ) = (m : ℝ) * (q : ℝ) + ((ℓ * r : ℕ) : ℝ) + (c : ℝ) := by
      dsimp [S]; push_cast; ring
    have hy_div : y = (θ + (q : ℝ)) / 5 := by linarith
    have hmx : (m : ℝ) * x = ((m : ℝ) * θ + (m : ℝ) * (q : ℝ)) / 5 + (m : ℝ) * (⌊x⌋ : ℝ) := by
      conv_lhs => rw [hx_eq, hy_div]
      ring
    rw [hmx, hθ_eq]
    push_cast at hS_def ⊢
    linarith
  rw [htotal, distInt_add_int]

private def goodSet123 : Finset (ZMod 5) := {1, 2, 3}

private lemma goodSet123_card : goodSet123.card = 3 := by decide

private lemma univ_zmod5_card : (Finset.univ : Finset (ZMod 5)).card = 5 := by decide

/-- Two-runner mod-`5` coset pigeonhole: for any real shifts `α, β : ℝ` and naturals `r₁, r₂` not
divisible by `5`, there exists `ℓ ∈ {0, 1, 2, 3, 4}` making both `α + ℓ r₁ / 5` and
`β + ℓ r₂ / 5` at distance `≥ 1 / 5` from `ℤ`. -/
lemma exists_two_cosets_mod5 (α β : ℝ) {r₁ r₂ : ℕ} (hr₁ : ¬ 5 ∣ r₁) (hr₂ : ¬ 5 ∣ r₂) :
    ∃ ℓ : Fin 5,
      (1 : ℝ) / 5 ≤ distInt (α + ((ℓ.val * r₁ : ℕ) : ℝ) / 5) ∧
      (1 : ℝ) / 5 ≤ distInt (β + ((ℓ.val * r₂ : ℕ) : ℝ) / 5) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hr₁_nz : (r₁ : ZMod 5) ≠ 0 := fun h0 ↦
    hr₁ ((ZMod.natCast_eq_zero_iff r₁ 5).mp h0)
  have hr₂_nz : (r₂ : ZMod 5) ≠ 0 := fun h0 ↦
    hr₂ ((ZMod.natCast_eq_zero_iff r₂ 5).mp h0)
  let q₁ : ZMod 5 := (⌊5 * Int.fract α⌋ : ZMod 5)
  let q₂ : ZMod 5 := (⌊5 * Int.fract β⌋ : ZMod 5)
  let f₁ : ZMod 5 → ZMod 5 := fun z ↦ (z - q₁) * (r₁ : ZMod 5)⁻¹
  let f₂ : ZMod 5 → ZMod 5 := fun z ↦ (z - q₂) * (r₂ : ZMod 5)⁻¹
  have hf₁_inj : Function.Injective f₁ := by
    intro z₁ z₂ h
    have h1 := congrArg (fun w ↦ w * (r₁ : ZMod 5) + q₁) h
    dsimp [f₁] at h1
    rw [inv_mul_cancel_right₀ hr₁_nz, inv_mul_cancel_right₀ hr₁_nz,
      sub_add_cancel, sub_add_cancel] at h1
    exact h1
  have hf₂_inj : Function.Injective f₂ := by
    intro z₁ z₂ h
    have h1 := congrArg (fun w ↦ w * (r₂ : ZMod 5) + q₂) h
    dsimp [f₂] at h1
    rw [inv_mul_cancel_right₀ hr₂_nz, inv_mul_cancel_right₀ hr₂_nz,
      sub_add_cancel, sub_add_cancel] at h1
    exact h1
  let G₁ : Finset (ZMod 5) := goodSet123.image f₁
  let G₂ : Finset (ZMod 5) := goodSet123.image f₂
  have hG₁ : G₁.card = 3 := by
    dsimp [G₁]; rw [Finset.card_image_of_injective _ hf₁_inj, goodSet123_card]
  have hG₂ : G₂.card = 3 := by
    dsimp [G₂]; rw [Finset.card_image_of_injective _ hf₂_inj, goodSet123_card]
  have hunion : (G₁ ∪ G₂).card ≤ 5 := by
    calc (G₁ ∪ G₂).card ≤ (Finset.univ : Finset (ZMod 5)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = 5 := univ_zmod5_card
  have hinter_pos : 0 < (G₁ ∩ G₂).card := by
    have hinc := Finset.card_union_add_card_inter G₁ G₂
    omega
  rcases Finset.card_pos.mp hinter_pos with ⟨ℓz, hℓz⟩
  rcases Finset.mem_inter.mp hℓz with ⟨h1, h2⟩
  refine ⟨⟨ℓz.val, ℓz.val_lt⟩, ?_, ?_⟩
  · rcases Finset.mem_image.mp h1 with ⟨z, hzT, hfz⟩
    have hMz : (1 : ZMod 5) * q₁ + (ℓz.val : ZMod 5) * (r₁ : ZMod 5) + 0 = z := by
      rw [ZMod.natCast_zmod_val, ← hfz]
      dsimp [f₁]
      rw [inv_mul_cancel_right₀ hr₁_nz]
      ring
    have hdec := distInt_mod5_decomp α 1 ℓz.val r₁
    dsimp at hdec
    have hα_eq : ((1 : ℕ) : ℝ) * α + ((ℓz.val * r₁ : ℕ) : ℝ) / 5 =
        α + ((ℓz.val * r₁ : ℕ) : ℝ) / 5 := by push_cast; ring
    rw [← hα_eq, hdec]
    have hc0 : ⌊((1 : ℕ) : ℝ) * Int.fract (5 * Int.fract α)⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; simp [Int.fract_nonneg],
        by push_cast; simp [Int.fract_lt_one]⟩
    have hM_eq : ((1 : ℕ) : ZMod 5) * (⌊5 * Int.fract α⌋ : ZMod 5) +
        (ℓz.val : ZMod 5) * (r₁ : ZMod 5) +
        ((⌊((1 : ℕ) : ℝ) * Int.fract (5 * Int.fract α)⌋ : ℤ) : ZMod 5) = z := by
      rw [hc0]; simpa [q₁] using hMz
    rw [hM_eq]
    have hz123 : z = 1 ∨ z = 2 ∨ z = 3 := by simpa [goodSet123] using hzT
    exact fifth_le_distInt_div5_add_fract hz123 (Int.fract_nonneg _) (Int.fract_lt_one _)
  · rcases Finset.mem_image.mp h2 with ⟨z, hzT, hfz⟩
    have hMz : (1 : ZMod 5) * q₂ + (ℓz.val : ZMod 5) * (r₂ : ZMod 5) + 0 = z := by
      rw [ZMod.natCast_zmod_val, ← hfz]
      dsimp [f₂]
      rw [inv_mul_cancel_right₀ hr₂_nz]
      ring
    have hdec := distInt_mod5_decomp β 1 ℓz.val r₂
    dsimp at hdec
    have hβ_eq : ((1 : ℕ) : ℝ) * β + ((ℓz.val * r₂ : ℕ) : ℝ) / 5 =
        β + ((ℓz.val * r₂ : ℕ) : ℝ) / 5 := by push_cast; ring
    rw [← hβ_eq, hdec]
    have hc0 : ⌊((1 : ℕ) : ℝ) * Int.fract (5 * Int.fract β)⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; simp [Int.fract_nonneg],
        by push_cast; simp [Int.fract_lt_one]⟩
    have hM_eq : ((1 : ℕ) : ZMod 5) * (⌊5 * Int.fract β⌋ : ZMod 5) +
        (ℓz.val : ZMod 5) * (r₂ : ZMod 5) +
        ((⌊((1 : ℕ) : ℝ) * Int.fract (5 * Int.fract β)⌋ : ℤ) : ZMod 5) = z := by
      rw [hc0]; simpa [q₂] using hMz
    rw [hM_eq]
    have hz123 : z = 1 ∨ z = 2 ∨ z = 3 := by simpa [goodSet123] using hzT
    exact fifth_le_distInt_div5_add_fract hz123 (Int.fract_nonneg _) (Int.fract_lt_one _)

private abbrev Carry4 := ℕ × ℕ × ℕ × ℕ

private def carries6Nat : List Carry4 :=
  [(0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 1), (0, 1, 1, 2), (0, 1, 2, 2), (0, 1, 2, 3)]

private def carryAt (ct : Carry4) (m : ℕ) : ℕ :=
  if m = 1 then ct.1
  else if m = 2 then ct.2.1
  else if m = 3 then ct.2.2.1
  else ct.2.2.2

private def isGoodSlotNat (ct : Carry4) (q r idx : ℕ) : Bool :=
  let m := idx / 5 + 1
  let ℓ := idx % 5
  let M := (m * q + ℓ * r + carryAt ct m) % 5
  decide (1 ≤ M ∧ M ≤ 3)

private def packBitsAux (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | base, k + 1 => (if f base then 1 else 0) + 2 * packBitsAux f (base + 1) k

private lemma testBit_packBitsAux (f : ℕ → Bool) :
    ∀ (k base i : ℕ), i < k → (packBitsAux f base k).testBit i = f (base + i)
  | 0, _, _, hi => by omega
  | k + 1, base, 0, _ => by
    unfold packBitsAux
    rw [Nat.testBit_zero, Nat.add_zero]
    cases f base <;> simp
  | k + 1, base, i + 1, hi => by
    unfold packBitsAux
    rw [Nat.testBit_succ]
    have hdiv : ((if f base then 1 else 0) + 2 * packBitsAux f (base + 1) k) / 2 =
        packBitsAux f (base + 1) k := by
      split_ifs <;> omega
    rw [hdiv, testBit_packBitsAux f k (base + 1) i (by omega)]
    congr 1; omega

private def maskOfProfileNat (ct : Carry4) (q r : ℕ) : ℕ :=
  packBitsAux (isGoodSlotNat ct q r) 0 20

private def masks60 : List ℕ :=
  [237006, 244174, 244519, 249660, 255443, 258855, 372570, 374454, 382797, 383659,
   387755, 387930, 437626, 439674, 439990, 448182, 448885, 453291, 466553, 473550,
   478675, 484819, 484967, 488039, 629998, 637735, 642286, 642876, 649020, 651513,
   700109, 701818, 710358, 711029, 711382, 715125, 732597, 732877, 734925, 742827,
   744150, 747957, 827283, 833785, 838894, 845724, 848121, 848796, 863669, 866125,
   873899, 874317, 874923, 879450, 925305, 925587, 932473, 937875, 943719, 947100]

private lemma masks60_lt_ok : (masks60.all fun m ↦ decide (m < 2 ^ 20)) = true := by decide

private lemma profileMasks_mem_ok :
    (carries6Nat.all fun ct ↦
      ([0, 1, 2, 3, 4] : List ℕ).all fun q ↦
        ([1, 2, 3, 4] : List ℕ).all fun r ↦
          decide (maskOfProfileNat ct q r ∈ masks60)) = true := by decide

private def allOrderedPairsFrom (P : ℕ → ℕ → Bool) : List ℕ → Bool
  | [] => true
  | x :: xs => (x :: xs).all (P x) && allOrderedPairsFrom P xs

private def allOrderedTriplesFrom : List ℕ → Bool
  | [] => true
  | x :: xs =>
      allOrderedPairsFrom (fun y z ↦ decide (0 < (x &&& y &&& z))) (x :: xs) &&
      allOrderedTriplesFrom xs

private lemma masks60_triples_ok : allOrderedTriplesFrom masks60 = true := by decide

private lemma of_allOrderedPairsFrom {P : ℕ → ℕ → Bool}
    (hsym : ∀ y z, P y z = P z y) {L : List ℕ}
    (h : allOrderedPairsFrom P L = true) {y z : ℕ} (hy : y ∈ L) (hz : z ∈ L) :
    P y z = true := by
  induction L with
  | nil => cases hy
  | cons a as ih =>
    unfold allOrderedPairsFrom at h
    rw [Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp hy with rfl | hya
    · exact h.1 z hz
    · rcases List.mem_cons.mp hz with rfl | hza
      · rw [hsym]; exact h.1 y hy
      · exact ih h.2 hya hza

private lemma masks60_land_pos {m1 m2 m3 : ℕ}
    (h1 : m1 ∈ masks60) (h2 : m2 ∈ masks60) (h3 : m3 ∈ masks60) :
    0 < (m1 &&& m2 &&& m3) := by
  have hrec : ∀ {L : List ℕ}, allOrderedTriplesFrom L = true →
      ∀ {a b c : ℕ}, a ∈ L → b ∈ L → c ∈ L → 0 < (a &&& b &&& c) := by
    intro L
    induction L with
    | nil => intro _ _ _ _ ha; cases ha
    | cons w ws ih =>
      intro h a b c ha hb hc
      unfold allOrderedTriplesFrom at h
      rw [Bool.and_eq_true] at h
      have hP : ∀ {u v : ℕ}, u ∈ w :: ws → v ∈ w :: ws → 0 < (w &&& u &&& v) := by
        intro u v hu hv
        have hsym : ∀ y z : ℕ,
            decide (0 < (w &&& y &&& z)) = decide (0 < (w &&& z &&& y)) := by
          intro y z
          have heq : (w &&& y &&& z) = (w &&& z &&& y) := by
            rw [Nat.and_assoc, Nat.and_comm y z, ← Nat.and_assoc]
          rw [heq]
        exact of_decide_eq_true (of_allOrderedPairsFrom hsym h.1 hu hv)
      rcases List.mem_cons.mp ha with rfl | haw
      · exact hP hb hc
      · rcases List.mem_cons.mp hb with rfl | hbw
        · have h0 := hP ha hc
          have heq : (b &&& a &&& c) = (a &&& b &&& c) := by
            rw [Nat.and_comm b a]
          rwa [heq] at h0
        · rcases List.mem_cons.mp hc with rfl | hcw
          · have h0 := hP ha hb
            have heq : (c &&& a &&& b) = (a &&& b &&& c) := by
              rw [Nat.and_assoc c a b, Nat.and_comm c (a &&& b)]
            rwa [heq] at h0
          · exact ih h.2 haw hbw hcw
  exact hrec masks60_triples_ok h1 h2 h3

private lemma exists_testBit_of_pos : ∀ {n : ℕ}, 0 < n → ∃ i : ℕ, n.testBit i = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hpos
    by_cases hodd : n % 2 = 1
    · refine ⟨0, ?_⟩
      rw [Nat.testBit_zero]; exact decide_eq_true hodd
    · have hdiv_pos : 0 < n / 2 := by omega
      have hdiv_lt : n / 2 < n := Nat.div_lt_self hpos (by omega)
      rcases ih (n / 2) hdiv_lt hdiv_pos with ⟨i, hi⟩
      refine ⟨i + 1, ?_⟩
      rwa [Nat.testBit_succ]

private lemma exists_carry6_of_fract (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) :
    ∃ ct ∈ carries6Nat, ∀ m ∈ ([1, 2, 3, 4] : List ℕ),
      ⌊(m : ℝ) * θ⌋ = ((carryAt ct m : ℕ) : ℤ) := by
  have hcheck : ∀ (ct : Carry4),
      ⌊(1 : ℝ) * θ⌋ = ct.1 ∧ ⌊(2 : ℝ) * θ⌋ = ct.2.1 ∧
      ⌊(3 : ℝ) * θ⌋ = ct.2.2.1 ∧ ⌊(4 : ℝ) * θ⌋ = ct.2.2.2 →
      ∀ m ∈ ([1, 2, 3, 4] : List ℕ), ⌊(m : ℝ) * θ⌋ = ((carryAt ct m : ℕ) : ℤ) := by
    rintro ⟨c1, c2, c3, c4⟩ ⟨h_1, h_2, h_3, h_4⟩ m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · simpa [carryAt] using h_1
    · simpa [carryAt] using h_2
    · simpa [carryAt] using h_3
    · simpa [carryAt] using h_4
  by_cases hc14 : θ < 1 / 4
  · refine ⟨(0, 0, 0, 0), by simp [carries6Nat], hcheck (0, 0, 0, 0) ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  · by_cases hc13 : θ < 1 / 3
    · refine ⟨(0, 0, 0, 1), by simp [carries6Nat], hcheck (0, 0, 0, 1) ⟨?_, ?_, ?_, ?_⟩⟩ <;>
        exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    · by_cases hc12 : θ < 1 / 2
      · refine ⟨(0, 0, 1, 1), by simp [carries6Nat], hcheck (0, 0, 1, 1) ⟨?_, ?_, ?_, ?_⟩⟩ <;>
          exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      · by_cases hc23 : θ < 2 / 3
        · refine ⟨(0, 1, 1, 2), by simp [carries6Nat], hcheck (0, 1, 1, 2) ⟨?_, ?_, ?_, ?_⟩⟩ <;>
            exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        · by_cases hc34 : θ < 3 / 4
          · refine ⟨(0, 1, 2, 2), by simp [carries6Nat], hcheck (0, 1, 2, 2) ⟨?_, ?_, ?_, ?_⟩⟩ <;>
              exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
          · refine ⟨(0, 1, 2, 3), by simp [carries6Nat], hcheck (0, 1, 2, 3) ⟨?_, ?_, ?_, ?_⟩⟩ <;>
              exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

private lemma mask_mem_of_real_nat (x : ℝ) {r : ℕ} (hr : ¬ 5 ∣ r) :
    ∃ m_mask ∈ masks60,
      ∀ idx < 20, m_mask.testBit idx = true →
        let m := idx / 5 + 1
        let ℓ := idx % 5
        (1 : ℝ) / 5 ≤ distInt ((m : ℝ) * x + ((ℓ * r : ℕ) : ℝ) / 5) := by
  let y : ℝ := Int.fract x
  have hy0 : 0 ≤ y := Int.fract_nonneg x
  have hy1 : y < 1 := Int.fract_lt_one x
  let qZ : ℤ := ⌊5 * y⌋
  have hq0 : 0 ≤ qZ := Int.floor_nonneg.mpr (by linarith)
  have hq5 : qZ < 5 := Int.floor_lt.mpr (by norm_num; linarith)
  let q : ℕ := qZ.toNat
  have hq_eq : (q : ℤ) = qZ := Int.toNat_of_nonneg hq0
  have hq_mem : q ∈ ([0, 1, 2, 3, 4] : List ℕ) := by
    have : q < 5 := by omega
    interval_cases q <;> simp
  let r5 : ℕ := r % 5
  have hr5_mem : r5 ∈ ([1, 2, 3, 4] : List ℕ) := by
    have hlt : r5 < 5 := Nat.mod_lt r (by omega)
    have hne0 : r5 ≠ 0 := fun h0 ↦ hr (Nat.dvd_of_mod_eq_zero h0)
    have hpos : 1 ≤ r5 := Nat.pos_of_ne_zero hne0
    interval_cases r5 <;> simp
  let θ : ℝ := Int.fract (5 * y)
  rcases exists_carry6_of_fract θ (Int.fract_nonneg _) (Int.fract_lt_one _) with
    ⟨ct, hct_mem, hct_fl⟩
  let m_mask : ℕ := maskOfProfileNat ct q r5
  have hm_mem : m_mask ∈ masks60 := by
    have hall := profileMasks_mem_ok
    rw [List.all_eq_true] at hall
    have h1 := hall ct hct_mem
    rw [List.all_eq_true] at h1
    have h2 := h1 q hq_mem
    rw [List.all_eq_true] at h2
    exact of_decide_eq_true (h2 r5 hr5_mem)
  refine ⟨m_mask, hm_mem, fun idx hidx hbit ↦ ?_⟩
  dsimp only
  dsimp [m_mask, maskOfProfileNat] at hbit
  rw [testBit_packBitsAux _ 20 0 idx hidx, Nat.zero_add] at hbit
  unfold isGoodSlotNat at hbit
  have hM_bounds := of_decide_eq_true hbit
  let m : ℕ := idx / 5 + 1
  let ℓ : ℕ := idx % 5
  have hm_list : m ∈ ([1, 2, 3, 4] : List ℕ) := by
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hm4 : m ≤ 4 := by dsimp [m]; omega
    interval_cases m <;> simp
  have hdec := distInt_mod5_decomp x m ℓ r
  dsimp at hdec
  change (1 : ℝ) / 5 ≤ distInt ((m : ℝ) * x + ((ℓ * r : ℕ) : ℝ) / 5)
  rw [hdec]
  have hc_eq : ⌊(m : ℝ) * Int.fract (5 * Int.fract x)⌋ = ((carryAt ct m : ℕ) : ℤ) :=
    hct_fl m hm_list
  let Mnat : ℕ := (m * q + ℓ * r5 + carryAt ct m) % 5
  have hM_eq : ((m : ZMod 5) * (⌊5 * Int.fract x⌋ : ZMod 5) +
      (ℓ : ZMod 5) * (r : ZMod 5) +
      (⌊(m : ℝ) * Int.fract (5 * Int.fract x)⌋ : ZMod 5)) = (Mnat : ZMod 5) := by
    change ((m : ZMod 5) * (qZ : ZMod 5) + (ℓ : ZMod 5) * (r : ZMod 5) +
      (⌊(m : ℝ) * Int.fract (5 * Int.fract x)⌋ : ZMod 5)) = (Mnat : ZMod 5)
    rw [← hq_eq, hc_eq]
    have hr_cast : (r : ZMod 5) = (r5 : ZMod 5) := by
      dsimp [r5]; rw [ZMod.natCast_mod r 5]
    rw [hr_cast]
    dsimp [Mnat]
    rw [ZMod.natCast_mod (m * q + ℓ * r5 + carryAt ct m) 5]
    push_cast; ring
  rw [hM_eq]
  have hM_123 : (Mnat : ZMod 5) = 1 ∨ (Mnat : ZMod 5) = 2 ∨ (Mnat : ZMod 5) = 3 := by
    have h1 : 1 ≤ Mnat := hM_bounds.1
    have h2 : Mnat ≤ 3 := hM_bounds.2
    interval_cases Mnat
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  exact fifth_le_distInt_div5_add_fract hM_123 (Int.fract_nonneg _) (Int.fract_lt_one _)

/-- **Universal `20`-Point Mod-`5` Shift-Scale Theorem**:
for any three real numbers `x₁, x₂, x₃ : ℝ` and any three naturals `r₁, r₂, r₃ : ℕ` not divisible
by `5`, there exist `m ∈ {1, 2, 3, 4}` and `ℓ ∈ {0, 1, 2, 3, 4}` such that
`1 / 5 ≤ distInt (m * xᵢ + (ℓ * rᵢ) / 5)` for `i = 1, 2, 3`. -/
theorem exists_mod5_shift_scale_three_reals (x₁ x₂ x₃ : ℝ) {r₁ r₂ r₃ : ℕ}
    (hr₁ : ¬ 5 ∣ r₁) (hr₂ : ¬ 5 ∣ r₂) (hr₃ : ¬ 5 ∣ r₃) :
    ∃ (m ℓ : ℕ), 1 ≤ m ∧ m ≤ 4 ∧ ℓ < 5 ∧
      (1 : ℝ) / 5 ≤ distInt ((m : ℝ) * x₁ + ((ℓ * r₁ : ℕ) : ℝ) / 5) ∧
      (1 : ℝ) / 5 ≤ distInt ((m : ℝ) * x₂ + ((ℓ * r₂ : ℕ) : ℝ) / 5) ∧
      (1 : ℝ) / 5 ≤ distInt ((m : ℝ) * x₃ + ((ℓ * r₃ : ℕ) : ℝ) / 5) := by
  rcases mask_mem_of_real_nat x₁ hr₁ with ⟨m1, hm1_mem, hm1_ok⟩
  rcases mask_mem_of_real_nat x₂ hr₂ with ⟨m2, hm2_mem, hm2_ok⟩
  rcases mask_mem_of_real_nat x₃ hr₃ with ⟨m3, hm3_mem, hm3_ok⟩
  have hpos := masks60_land_pos hm1_mem hm2_mem hm3_mem
  rcases exists_testBit_of_pos hpos with ⟨idx, hbit⟩
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hbit
  rcases hbit with ⟨⟨hb1, hb2⟩, hb3⟩
  have hm1_lt : m1 < 2 ^ 20 := by
    have hall := masks60_lt_ok
    rw [List.all_eq_true] at hall
    exact of_decide_eq_true (hall m1 hm1_mem)
  have hidx_lt : idx < 20 := by
    by_contra hge
    have hpow : 2 ^ 20 ≤ 2 ^ idx := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt : m1 < 2 ^ idx := lt_of_lt_of_le hm1_lt hpow
    rw [Nat.testBit_lt_two_pow hlt] at hb1
    cases hb1
  refine ⟨idx / 5 + 1, idx % 5, by omega, by omega, by omega,
    hm1_ok idx hidx_lt hb1, hm2_ok idx hidx_lt hb2, hm3_ok idx hidx_lt hb3⟩

/-! ### Section 2: Four-Runner Lonely Runner Theorem (`LRC(4)` and `LRC(≤ 4)`) -/

private lemma fifth_le_distInt_nat_div5 {u : ℕ} (hu : ¬ 5 ∣ u) :
    (1 : ℝ) / 5 ≤ distInt ((u : ℝ) / 5) := by
  have heq : (u : ℝ) / 5 = ((u % 5 : ℕ) : ℝ) / 5 + (((u / 5 : ℕ) : ℤ) : ℝ) := by
    have hdiv : 5 * (u / 5) + u % 5 = u := Nat.div_add_mod u 5
    have hR : (5 : ℝ) * ((u / 5 : ℕ) : ℝ) + ((u % 5 : ℕ) : ℝ) = (u : ℝ) := by
      exact_mod_cast hdiv
    have hcast : (((u / 5 : ℕ) : ℤ) : ℝ) = ((u / 5 : ℕ) : ℝ) := Int.cast_natCast (u / 5)
    rw [hcast]; linarith
  have hper : distInt ((u : ℝ) / 5) = distInt (((u % 5 : ℕ) : ℝ) / 5) := by
    rw [heq, distInt_add_int]
  rw [hper]
  let r : ℕ := u % 5
  have hr_lt : r < 5 := Nat.mod_lt u (by omega)
  have hr_ne : r ≠ 0 := fun h0 ↦ hu (Nat.dvd_of_mod_eq_zero h0)
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr_ne
  change (1 : ℝ) / 5 ≤ distInt ((r : ℝ) / 5)
  interval_cases r <;>
    · rw [distInt_of_mem_Ico (by norm_num) (by norm_num)]; norm_num

private lemma lrc4_zero_mul5 {u₁ u₂ u₃ u₄ : ℕ}
    (h1 : ¬ 5 ∣ u₁) (h2 : ¬ 5 ∣ u₂) (h3 : ¬ 5 ∣ u₃) (h4 : ¬ 5 ∣ u₄) :
    ∃ t : ℝ, (1 / 5 : ℝ) ≤ distInt (t * (u₁ : ℝ)) ∧
      (1 / 5 : ℝ) ≤ distInt (t * (u₂ : ℝ)) ∧
      (1 / 5 : ℝ) ≤ distInt (t * (u₃ : ℝ)) ∧
      (1 / 5 : ℝ) ≤ distInt (t * (u₄ : ℝ)) := by
  refine ⟨1 / 5, ?_, ?_, ?_, ?_⟩
  · have : (1 / 5 : ℝ) * (u₁ : ℝ) = (u₁ : ℝ) / 5 := by ring
    rw [this]; exact fifth_le_distInt_nat_div5 h1
  · have : (1 / 5 : ℝ) * (u₂ : ℝ) = (u₂ : ℝ) / 5 := by ring
    rw [this]; exact fifth_le_distInt_nat_div5 h2
  · have : (1 / 5 : ℝ) * (u₃ : ℝ) = (u₃ : ℝ) / 5 := by ring
    rw [this]; exact fifth_le_distInt_nat_div5 h3
  · have : (1 / 5 : ℝ) * (u₄ : ℝ) = (u₄ : ℝ) / 5 := by ring
    rw [this]; exact fifth_le_distInt_nat_div5 h4

private lemma lrc4_one_mul5 {x y z w : ℕ} (hx : 0 < x)
    (hx5 : 5 ∣ x) (hy5 : ¬ 5 ∣ y) (hz5 : ¬ 5 ∣ z) (hw5 : ¬ 5 ∣ w) :
    ∃ t : ℝ, (1 / 5 : ℝ) ≤ distInt (t * (x : ℝ)) ∧
      (1 / 5 : ℝ) ≤ distInt (t * (y : ℝ)) ∧
      (1 / 5 : ℝ) ≤ distInt (t * (z : ℝ)) ∧
      (1 / 5 : ℝ) ≤ distInt (t * (w : ℝ)) := by
  let x₁ : ℝ := (y : ℝ) / (5 * (x : ℝ))
  let x₂ : ℝ := (z : ℝ) / (5 * (x : ℝ))
  let x₃ : ℝ := (w : ℝ) / (5 * (x : ℝ))
  rcases exists_mod5_shift_scale_three_reals x₁ x₂ x₃ hy5 hz5 hw5 with
    ⟨m, ℓ, hm1, hm4, _, h_y, h_z, h_w⟩
  have hm_ndvd : ¬ 5 ∣ m := by omega
  let t : ℝ := (m : ℝ) / (5 * (x : ℝ)) + (ℓ : ℝ) / 5
  have hxR : (x : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · rcases hx5 with ⟨x', hx_eq⟩
    have htx : t * (x : ℝ) = (m : ℝ) / 5 + (((ℓ * x' : ℕ) : ℤ) : ℝ) := by
      dsimp [t]
      rw [add_mul]
      have h1 : (m : ℝ) / (5 * (x : ℝ)) * (x : ℝ) = (m : ℝ) / 5 := by field_simp [hxR]
      have h2 : (ℓ : ℝ) / 5 * (x : ℝ) = ((ℓ * x' : ℕ) : ℝ) := by
        rw [hx_eq]; push_cast; ring
      rw [h1, h2]; push_cast; ring
    rw [htx, distInt_add_int]
    exact fifth_le_distInt_nat_div5 hm_ndvd
  · have hty : t * (y : ℝ) = (m : ℝ) * x₁ + ((ℓ * y : ℕ) : ℝ) / 5 := by
      dsimp [t, x₁]; push_cast; ring
    rw [hty]; exact h_y
  · have htz : t * (z : ℝ) = (m : ℝ) * x₂ + ((ℓ * z : ℕ) : ℝ) / 5 := by
      dsimp [t, x₂]; push_cast; ring
    rw [htz]; exact h_z
  · have htw : t * (w : ℝ) = (m : ℝ) * x₃ + ((ℓ * w : ℕ) : ℝ) / 5 := by
      dsimp [t, x₃]; push_cast; ring
    rw [htw]; exact h_w

private lemma lrc4_two_mul5 {x₁ x₂ y₁ y₂ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hx₁5 : 5 ∣ x₁) (hx₂5 : 5 ∣ x₂) (hy₁5 : ¬ 5 ∣ y₁) (hy₂5 : ¬ 5 ∣ y₂) :
    ∃ t : ℝ, (1 / 5 : ℝ) ≤ distInt (t * (x₁ : ℝ)) ∧
      (1 / 5 : ℝ) ≤ distInt (t * (x₂ : ℝ)) ∧
      (1 / 5 : ℝ) ≤ distInt (t * (y₁ : ℝ)) ∧
      (1 / 5 : ℝ) ≤ distInt (t * (y₂ : ℝ)) := by
  rcases hx₁5 with ⟨a₁, rfl⟩
  rcases hx₂5 with ⟨a₂, rfl⟩
  have ha₁ : 0 < a₁ := by omega
  have ha₂ : 0 < a₂ := by omega
  rcases lonely_runner_two_nat ha₁ ha₂ with ⟨t₀, ht₀1, ht₀2⟩
  rcases exists_two_cosets_mod5 (t₀ * (y₁ : ℝ) / 5) (t₀ * (y₂ : ℝ) / 5) hy₁5 hy₂5 with
    ⟨ℓ, hℓ1, hℓ2⟩
  let t : ℝ := (t₀ + (ℓ.val : ℝ)) / 5
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · have heq : t * ((5 * a₁ : ℕ) : ℝ) = t₀ * (a₁ : ℝ) + (((ℓ.val * a₁ : ℕ) : ℤ) : ℝ) := by
      dsimp [t]; push_cast; ring
    rw [heq, distInt_add_int]
    linarith
  · have heq : t * ((5 * a₂ : ℕ) : ℝ) = t₀ * (a₂ : ℝ) + (((ℓ.val * a₂ : ℕ) : ℤ) : ℝ) := by
      dsimp [t]; push_cast; ring
    rw [heq, distInt_add_int]
    linarith
  · have heq : t * (y₁ : ℝ) = t₀ * (y₁ : ℝ) / 5 + ((ℓ.val * y₁ : ℕ) : ℝ) / 5 := by
      dsimp [t]; push_cast; ring
    rw [heq]; exact hℓ1
  · have heq : t * (y₂ : ℝ) = t₀ * (y₂ : ℝ) / 5 + ((ℓ.val * y₂ : ℕ) : ℝ) / 5 := by
      dsimp [t]; push_cast; ring
    rw [heq]; exact hℓ2

private lemma lrc4_three_mul5 {x₁ x₂ x₃ w : ℕ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hx₃ : 0 < x₃)
    (hx₁5 : 5 ∣ x₁) (hx₂5 : 5 ∣ x₂) (hx₃5 : 5 ∣ x₃) (hw5 : ¬ 5 ∣ w) :
    ∃ t : ℝ, (1 / 5 : ℝ) ≤ distInt (t * (x₁ : ℝ)) ∧
      (1 / 5 : ℝ) ≤ distInt (t * (x₂ : ℝ)) ∧
      (1 / 5 : ℝ) ≤ distInt (t * (x₃ : ℝ)) ∧
      (1 / 5 : ℝ) ≤ distInt (t * (w : ℝ)) := by
  rcases hx₁5 with ⟨a₁, rfl⟩
  rcases hx₂5 with ⟨a₂, rfl⟩
  rcases hx₃5 with ⟨a₃, rfl⟩
  have ha₁ : 0 < a₁ := by omega
  have ha₂ : 0 < a₂ := by omega
  have ha₃ : 0 < a₃ := by omega
  rcases lonely_runner_three_nat ha₁ ha₂ ha₃ with ⟨t₀, ht₀1, ht₀2, ht₀3⟩
  rcases exists_two_cosets_mod5 (t₀ * (w : ℝ) / 5) (t₀ * (w : ℝ) / 5) hw5 hw5 with
    ⟨ℓ, hℓ, _⟩
  let t : ℝ := (t₀ + (ℓ.val : ℝ)) / 5
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · have heq : t * ((5 * a₁ : ℕ) : ℝ) = t₀ * (a₁ : ℝ) + (((ℓ.val * a₁ : ℕ) : ℤ) : ℝ) := by
      dsimp [t]; push_cast; ring
    rw [heq, distInt_add_int]; linarith
  · have heq : t * ((5 * a₂ : ℕ) : ℝ) = t₀ * (a₂ : ℝ) + (((ℓ.val * a₂ : ℕ) : ℤ) : ℝ) := by
      dsimp [t]; push_cast; ring
    rw [heq, distInt_add_int]; linarith
  · have heq : t * ((5 * a₃ : ℕ) : ℝ) = t₀ * (a₃ : ℝ) + (((ℓ.val * a₃ : ℕ) : ℤ) : ℝ) := by
      dsimp [t]; push_cast; ring
    rw [heq, distInt_add_int]; linarith
  · have heq : t * (w : ℝ) = t₀ * (w : ℝ) / 5 + ((ℓ.val * w : ℕ) : ℝ) / 5 := by
      dsimp [t]; push_cast; ring
    rw [heq]; exact hℓ

/-- **Four-Speed Lonely Runner Theorem (`LRC(4)`)**:
for any four positive natural numbers `a, b, c, d > 0`, there exists `t : ℝ` such that
`1 / 5 ≤ distInt (t * a)`, `1 / 5 ≤ distInt (t * b)`, `1 / 5 ≤ distInt (t * c)`, and
`1 / 5 ≤ distInt (t * d)`. -/
theorem lonely_runner_four_nat {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∃ t : ℝ, (1 / 5 : ℝ) ≤ distInt (t * (a : ℝ)) ∧
      (1 / 5 : ℝ) ≤ distInt (t * (b : ℝ)) ∧
      (1 / 5 : ℝ) ≤ distInt (t * (c : ℝ)) ∧
      (1 / 5 : ℝ) ≤ distInt (t * (d : ℝ)) := by
  let g₁ := Nat.gcd a b
  let g₂ := Nat.gcd c d
  let g := Nat.gcd g₁ g₂
  have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left b ha
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left g₂ hg₁_pos
  have hga : g ∣ a := Nat.dvd_trans (Nat.gcd_dvd_left g₁ g₂) (Nat.gcd_dvd_left a b)
  have hgb : g ∣ b := Nat.dvd_trans (Nat.gcd_dvd_left g₁ g₂) (Nat.gcd_dvd_right a b)
  have hgc : g ∣ c := Nat.dvd_trans (Nat.gcd_dvd_right g₁ g₂) (Nat.gcd_dvd_left c d)
  have hgd : g ∣ d := Nat.dvd_trans (Nat.gcd_dvd_right g₁ g₂) (Nat.gcd_dvd_right c d)
  let a' := a / g
  let b' := b / g
  let c' := c / g
  let d' := d / g
  have ha_eq : a = g * a' := (Nat.mul_div_cancel' hga).symm
  have hb_eq : b = g * b' := (Nat.mul_div_cancel' hgb).symm
  have hc_eq : c = g * c' := (Nat.mul_div_cancel' hgc).symm
  have hd_eq : d = g * d' := (Nat.mul_div_cancel' hgd).symm
  have ha' : 0 < a' := Nat.div_pos (Nat.le_of_dvd ha hga) hg_pos
  have hb' : 0 < b' := Nat.div_pos (Nat.le_of_dvd hb hgb) hg_pos
  have hc' : 0 < c' := Nat.div_pos (Nat.le_of_dvd hc hgc) hg_pos
  have hd' : 0 < d' := Nat.div_pos (Nat.le_of_dvd hd hgd) hg_pos
  have hnot_all5 : ¬ (5 ∣ a' ∧ 5 ∣ b' ∧ 5 ∣ c' ∧ 5 ∣ d') := by
    rintro ⟨h1, h2, h3, h4⟩
    have hdvd1 : 5 * g ∣ g₁ := Nat.dvd_gcd
      (ha_eq ▸ Nat.mul_dvd_mul_left g h1 |> fun h ↦ by rw [Nat.mul_comm 5 g]; exact h)
      (hb_eq ▸ Nat.mul_dvd_mul_left g h2 |> fun h ↦ by rw [Nat.mul_comm 5 g]; exact h)
    have hdvd2 : 5 * g ∣ g₂ := Nat.dvd_gcd
      (hc_eq ▸ Nat.mul_dvd_mul_left g h3 |> fun h ↦ by rw [Nat.mul_comm 5 g]; exact h)
      (hd_eq ▸ Nat.mul_dvd_mul_left g h4 |> fun h ↦ by rw [Nat.mul_comm 5 g]; exact h)
    have hdvdg : 5 * g ∣ g := Nat.dvd_gcd hdvd1 hdvd2
    have hle : 5 * g ≤ g := Nat.le_of_dvd hg_pos hdvdg
    omega
  have hprim : ∃ t' : ℝ,
      (1 / 5 : ℝ) ≤ distInt (t' * (a' : ℝ)) ∧
      (1 / 5 : ℝ) ≤ distInt (t' * (b' : ℝ)) ∧
      (1 / 5 : ℝ) ≤ distInt (t' * (c' : ℝ)) ∧
      (1 / 5 : ℝ) ≤ distInt (t' * (d' : ℝ)) := by
    by_cases ha5 : 5 ∣ a' <;> by_cases hb5 : 5 ∣ b' <;>
      by_cases hc5 : 5 ∣ c' <;> by_cases hd5 : 5 ∣ d'
    · exact False.elim (hnot_all5 ⟨ha5, hb5, hc5, hd5⟩)
    · exact lrc4_three_mul5 ha' hb' hc' ha5 hb5 hc5 hd5
    · rcases lrc4_three_mul5 ha' hb' hd' ha5 hb5 hd5 hc5 with ⟨t, h1, h2, h4, h3⟩
      exact ⟨t, h1, h2, h3, h4⟩
    · exact lrc4_two_mul5 ha' hb' ha5 hb5 hc5 hd5
    · rcases lrc4_three_mul5 ha' hc' hd' ha5 hc5 hd5 hb5 with ⟨t, h1, h3, h4, h2⟩
      exact ⟨t, h1, h2, h3, h4⟩
    · rcases lrc4_two_mul5 ha' hc' ha5 hc5 hb5 hd5 with ⟨t, h1, h3, h2, h4⟩
      exact ⟨t, h1, h2, h3, h4⟩
    · rcases lrc4_two_mul5 ha' hd' ha5 hd5 hb5 hc5 with ⟨t, h1, h4, h2, h3⟩
      exact ⟨t, h1, h2, h3, h4⟩
    · exact lrc4_one_mul5 ha' ha5 hb5 hc5 hd5
    · rcases lrc4_three_mul5 hb' hc' hd' hb5 hc5 hd5 ha5 with ⟨t, h2, h3, h4, h1⟩
      exact ⟨t, h1, h2, h3, h4⟩
    · rcases lrc4_two_mul5 hb' hc' hb5 hc5 ha5 hd5 with ⟨t, h2, h3, h1, h4⟩
      exact ⟨t, h1, h2, h3, h4⟩
    · rcases lrc4_two_mul5 hb' hd' hb5 hd5 ha5 hc5 with ⟨t, h2, h4, h1, h3⟩
      exact ⟨t, h1, h2, h3, h4⟩
    · rcases lrc4_one_mul5 hb' hb5 ha5 hc5 hd5 with ⟨t, h2, h1, h3, h4⟩
      exact ⟨t, h1, h2, h3, h4⟩
    · rcases lrc4_two_mul5 hc' hd' hc5 hd5 ha5 hb5 with ⟨t, h3, h4, h1, h2⟩
      exact ⟨t, h1, h2, h3, h4⟩
    · rcases lrc4_one_mul5 hc' hc5 ha5 hb5 hd5 with ⟨t, h3, h1, h2, h4⟩
      exact ⟨t, h1, h2, h3, h4⟩
    · rcases lrc4_one_mul5 hd' hd5 ha5 hb5 hc5 with ⟨t, h4, h1, h2, h3⟩
      exact ⟨t, h1, h2, h3, h4⟩
    · exact lrc4_zero_mul5 ha5 hb5 hc5 hd5
  rcases hprim with ⟨t', h1, h2, h3, h4⟩
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg_pos)
  refine ⟨t' / (g : ℝ), ?_, ?_, ?_, ?_⟩
  · have : t' / (g : ℝ) * (a : ℝ) = t' * (a' : ℝ) := by
      rw [ha_eq]; push_cast; field_simp [hgR]
    rwa [this]
  · have : t' / (g : ℝ) * (b : ℝ) = t' * (b' : ℝ) := by
      rw [hb_eq]; push_cast; field_simp [hgR]
    rwa [this]
  · have : t' / (g : ℝ) * (c : ℝ) = t' * (c' : ℝ) := by
      rw [hc_eq]; push_cast; field_simp [hgR]
    rwa [this]
  · have : t' / (g : ℝ) * (d : ℝ) = t' * (d' : ℝ) := by
      rw [hd_eq]; push_cast; field_simp [hgR]
    rwa [this]

/-- **Four-Speed Lonely Runner Theorem with Repeated/Signed Speeds (`LRC(≤ 4)`)**:
for every `m : ℕ` and every tuple `v : Fin m → ℤ` of nonzero integers whose absolute values take
at most `4` distinct values, there exists `t : ℝ` such that `1 / 5 ≤ distInt (t * v i)` for all
`i : Fin m`. -/
theorem lonely_runner_le_four_distinct_abs {m : ℕ} (v : Fin m → ℤ)
    (hnz : ∀ i : Fin m, v i ≠ 0)
    (hcard : (Finset.univ.image fun i : Fin m ↦ (v i).natAbs).card ≤ 4) :
    ∃ t : ℝ, ∀ i : Fin m, (1 / 5 : ℝ) ≤ distInt (t * (v i : ℝ)) := by
  by_cases hle3 : (Finset.univ.image fun i : Fin m ↦ (v i).natAbs).card ≤ 3
  · rcases lonely_runner_le_three_distinct_abs v hnz hle3 with ⟨t, ht⟩
    exact ⟨t, fun i ↦ le_trans (by norm_num) (ht i)⟩
  · let S := Finset.univ.image fun i : Fin m ↦ (v i).natAbs
    have hS_eq4 : S.card = 4 := by dsimp [S]; omega
    have hS_pos : ∀ x ∈ S, 0 < x := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Int.natAbs_pos.mpr (hnz i)
    rcases Finset.card_eq_four.mp hS_eq4 with ⟨a, b, c, d, _, _, _, _, _, _, hS⟩
    have ha : 0 < a := hS_pos a (by rw [hS]; simp)
    have hb : 0 < b := hS_pos b (by rw [hS]; simp)
    have hc : 0 < c := hS_pos c (by rw [hS]; simp)
    have hd : 0 < d := hS_pos d (by rw [hS]; simp)
    rcases lonely_runner_four_nat ha hb hc hd with ⟨t, hta, htb, htc, htd⟩
    refine ⟨t, fun i ↦ ?_⟩
    have hmem : (v i).natAbs ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [hS] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hti : (1 / 5 : ℝ) ≤ distInt (t * (((v i).natAbs : ℕ) : ℝ)) := by
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hta
      · exact htb
      · exact htc
      · exact htd
    rcases Int.natAbs_eq (v i) with hpos | hneg
    · have hvR : (v i : ℝ) = (((v i).natAbs : ℕ) : ℝ) := by
        have : (v i : ℝ) = (((v i).natAbs : ℤ) : ℝ) := congrArg Int.cast hpos
        simpa using this
      rwa [hvR]
    · have hvR : (v i : ℝ) = -(((v i).natAbs : ℕ) : ℝ) := by
        have : (v i : ℝ) = ((-((v i).natAbs : ℤ) : ℤ) : ℝ) := congrArg Int.cast hneg
        simpa using this
      have : t * (v i : ℝ) = -(t * (((v i).natAbs : ℕ) : ℝ)) := by rw [hvR]; ring
      rw [this, distInt_neg]
      exact hti

/-! ### Section 3: General Codimension-`d` Coalescing and Codimension-`≤ 3` Subtorus Bound -/

/-- **General Subtorus Coalescing Theorem for Codimension `≤ d` via Rational Maximum-Slope Pivoting**:
for any `d : ℕ` and any `k × m` integer matrix `u : Fin k → Fin m → ℤ` with `m ≤ k + d`,
`ℚ`-linearly independent rows, and no identically zero column, there exists an integer row
combination `c : Fin k → ℤ` whose speeds `w j = ∑_r c_r u_{r, j}` are all nonzero and assume at
most `d + 1` distinct absolute values (Giri & Kravitz 2026, Lemma 3.3; Yi, Gill, Kim & Bu
2026, Lemma 11.2). -/
theorem codim_le_d_coalescing (d : ℕ) :
    ∀ (m k : ℕ) (u : Fin k → Fin m → ℤ),
      m ≤ k + d →
      LinearIndependent ℚ (fun r : Fin k ↦ fun j : Fin m ↦ (u r j : ℚ)) →
      (∀ j : Fin m, ∃ r : Fin k, u r j ≠ 0) →
      ∃ c : Fin k → ℤ,
        (∀ j : Fin m, (∑ r : Fin k, c r * u r j) ≠ 0) ∧
        (Finset.univ.image (fun j : Fin m ↦ (∑ r : Fin k, c r * u r j).natAbs)).card ≤ d + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro k u hmk hli hcol
    by_cases hmd : m ≤ d + 1
    · rcases exists_linear_comb_all_nonzero u hcol with ⟨c, hc_nz⟩
      refine ⟨c, hc_nz, ?_⟩
      calc
        (Finset.univ.image (fun j : Fin m ↦ (∑ r : Fin k, c r * u r j).natAbs)).card
          ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := by simp
        _ ≤ d + 1 := hmd
    · rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
      have hk2 : 2 ≤ k := by omega
      let a : Fin (m' + 1) := ⟨0, by omega⟩
      let colQ : Fin (m' + 1) → (Fin k → ℚ) := fun j r ↦ (u r j : ℚ)
      have hcolQ_nz : ∀ j : Fin (m' + 1), colQ j ≠ 0 := by
        intro j h0
        rcases hcol j with ⟨r, hr⟩
        have hr0 : (u r j : ℚ) = 0 := congrArg (fun f ↦ f r) h0
        exact hr (by exact_mod_cast hr0)
      have hex_b0 : ∃ b₀ : Fin (m' + 1), ¬ ∃ γ : ℚ, colQ b₀ = γ • colQ a := by
        by_contra hall
        have hall' : ∀ j : Fin (m' + 1), ∃ γ : ℚ, colQ j = γ • colQ a := fun j ↦ by
          by_contra hj; exact hall ⟨j, hj⟩
        choose γ hγ using hall'
        let rowQ : Fin k → (Fin (m' + 1) → ℚ) := fun r j ↦ (u r j : ℚ)
        have hspan : Submodule.span ℚ (Set.range rowQ) ≤ Submodule.span ℚ ({γ} : Set _) := by
          rw [Submodule.span_le]
          rintro _ ⟨r, rfl⟩
          have hr_eq : rowQ r = (u r a : ℚ) • γ := by
            ext j
            have hj := congrArg (fun f ↦ f r) (hγ j)
            dsimp [rowQ, colQ] at hj ⊢
            rw [hj, mul_comm]
          rw [hr_eq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        have hdim_row : Module.finrank ℚ (Submodule.span ℚ (Set.range rowQ)) = k := by
          simpa using finrank_span_eq_card hli
        have hdim_le : Module.finrank ℚ (Submodule.span ℚ (Set.range rowQ)) ≤ 1 := by
          calc
            Module.finrank ℚ (Submodule.span ℚ (Set.range rowQ))
              ≤ Module.finrank ℚ (Submodule.span ℚ ({γ} : Set _)) := Submodule.finrank_mono hspan
            _ ≤ 1 := le_trans (finrank_span_le_card ({γ} : Set _)) (by simp)
        omega
      rcases hex_b0 with ⟨b₀, hb₀⟩
      have huniq : ∀ (α₁ β₁ α₂ β₂ : ℚ),
          α₁ • colQ a + β₁ • colQ b₀ = α₂ • colQ a + β₂ • colQ b₀ →
          α₁ = α₂ ∧ β₁ = β₂ := by
        intro α₁ β₁ α₂ β₂ heq
        have hβ : β₁ = β₂ := by
          by_contra hne
          have hsub : β₁ - β₂ ≠ 0 := sub_ne_zero.mpr hne
          have hb0_eq : colQ b₀ = ((α₂ - α₁) / (β₁ - β₂)) • colQ a := by
            ext r
            have hr := congrArg (fun f ↦ f r) heq
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr
            have hmul : (β₁ - β₂) * colQ b₀ r = (α₂ - α₁) * colQ a r := by linarith
            calc
              colQ b₀ r = ((β₁ - β₂) * colQ b₀ r) / (β₁ - β₂) :=
                (mul_div_cancel_left₀ _ hsub).symm
              _ = ((α₂ - α₁) / (β₁ - β₂)) * colQ a r := by rw [hmul, div_mul_eq_mul_div]
          exact hb₀ ⟨(α₂ - α₁) / (β₁ - β₂), hb0_eq⟩
        subst hβ
        have hα_smul : (α₁ - α₂) • colQ a = 0 := by
          ext r
          have hr := congrArg (fun f ↦ f r) heq
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr ⊢
          linarith
        rcases smul_eq_zero.mp hα_smul with h0 | hca
        · exact ⟨sub_eq_zero.mp h0, rfl⟩
        · exact (hcolQ_nz a hca).elim
      let inPlane (j : Fin (m' + 1)) : Prop :=
        ∃ α β : ℚ, β ≠ 0 ∧ colQ j = α • colQ a + β • colQ b₀
      classical
      let J : Finset (Fin (m' + 1)) := Finset.univ.filter inPlane
      have hb₀_in : inPlane b₀ := ⟨0, 1, one_ne_zero, by simp⟩
      have hJ_ne : J.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hb₀_in⟩⟩
      let slope (j : Fin (m' + 1)) : ℚ :=
        if hj : inPlane j then
          let α := hj.choose
          let β := hj.choose_spec.choose
          |α / β|
        else 0
      have hslope_eq : ∀ (j : Fin (m' + 1)) (α β : ℚ),
          β ≠ 0 → colQ j = α • colQ a + β • colQ b₀ → slope j = |α / β| := by
        intro j α β hβ hj_eq
        have hj : inPlane j := ⟨α, β, hβ, hj_eq⟩
        simp only [slope, hj, ↓reduceDIte]
        have hspec := hj.choose_spec.choose_spec
        rcases huniq hj.choose hj.choose_spec.choose α β (hspec.2.symm.trans hj_eq) with ⟨rfl, rfl⟩
        rfl
      rcases J.exists_max_image slope hJ_ne with ⟨b, hbJ, hb_max⟩
      have hb_in : inPlane b := (Finset.mem_filter.mp hbJ).2
      rcases hb_in with ⟨αb, βb, hβb_nz, hb_eq⟩
      have hb_slope : slope b = |αb / βb| := hslope_eq b αb βb hβb_nz hb_eq
      have hb_ne_a : b ≠ a := by
        intro hba
        rw [hba] at hb_eq
        have ha_eq : colQ a = (1 : ℚ) • colQ a + (0 : ℚ) • colQ b₀ := by simp
        rcases huniq αb βb 1 0 (hb_eq.symm.trans ha_eq) with ⟨_, hβ0⟩
        exact hβb_nz hβ0
      let σ : ℤ := if 0 ≤ αb then 1 else -1
      have hσ_add : |(σ : ℚ) + αb| = 1 + |αb| := by
        dsimp [σ]
        split_ifs with hnn
        · rw [abs_of_nonneg hnn]
          have hpos : (0 : ℚ) ≤ (1 : ℤ) + αb := by push_cast; linarith
          rw [abs_of_nonneg hpos]; push_cast; ring
        · have hlt : αb < 0 := lt_of_not_ge hnn
          rw [abs_of_neg hlt]
          have hneg : ((-1 : ℤ) : ℚ) + αb < 0 := by push_cast; linarith
          rw [abs_of_neg hneg]; push_cast; ring
      let ϕ : Fin k → ℤ := fun r ↦ σ * u r a + u r b
      let ϕQ : Fin k → ℚ := fun r ↦ (ϕ r : ℚ)
      have hϕQ_eq : ϕQ = ((σ : ℚ) + αb) • colQ a + βb • colQ b₀ := by
        ext r
        have hbr : (u r b : ℚ) = αb * (u r a : ℚ) + βb * (u r b₀ : ℚ) := by
          simpa [colQ] using congrArg (fun f ↦ f r) hb_eq
        change ((σ * u r a + u r b : ℤ) : ℚ) =
          ((σ : ℚ) + αb) * (u r a : ℚ) + βb * (u r b₀ : ℚ)
        push_cast; rw [hbr]; ring
      have hnot_prop : ∀ (j : Fin (m' + 1)) (μ : ℚ), colQ j ≠ μ • ϕQ := by
        intro j μ hprop
        have hμ_nz : μ ≠ 0 := by
          intro h0; rw [h0, zero_smul] at hprop; exact hcolQ_nz j hprop
        have hj_decomp : colQ j = (μ * ((σ : ℚ) + αb)) • colQ a + (μ * βb) • colQ b₀ := by
          rw [hprop, hϕQ_eq, smul_add, smul_smul, smul_smul]
        have hμβ_nz : μ * βb ≠ 0 := mul_ne_zero hμ_nz hβb_nz
        have hj_in : j ∈ J :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨_, _, hμβ_nz, hj_decomp⟩⟩
        have hj_slope : slope j = (1 + |αb|) / |βb| := by
          rw [hslope_eq j (μ * ((σ : ℚ) + αb)) (μ * βb) hμβ_nz hj_decomp]
          rw [mul_div_mul_left _ _ hμ_nz, abs_div, hσ_add]
        have hle := hb_max j hj_in
        rw [hj_slope, hb_slope, abs_div] at hle
        have hβ_pos : (0 : ℚ) < |βb| := abs_pos.mpr hβb_nz
        have hgt : |αb| / |βb| < (1 + |αb|) / |βb| :=
          div_lt_div_of_pos_right (by linarith) hβ_pos
        exact not_le_of_gt hgt hle
      let Cϕ : Fin 1 → Fin k → ℤ := fun _ r ↦ ϕ r
      rcases kernel_subtorus_of_intMatrix Cϕ with
        ⟨k', B, hk_le, hB_liQ, hB_ker, _, _, hB_orth⟩
      let uM : Fin k' → Fin (m' + 1) → ℤ := fun s j ↦ ∑ r : Fin k, B s r * u r j
      have huM_ab : ∀ s : Fin k', uM s b = (-σ) * uM s a := by
        intro s
        have h0 : intMatVec Cϕ (B s) 0 = 0 := congrArg (fun f ↦ f 0) (hB_ker s)
        dsimp [intMatVec, Cϕ, ϕ] at h0
        have hsum : (∑ r : Fin k, (σ * u r a + u r b) * B s r) =
            σ * uM s a + uM s b := by
          dsimp [uM]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hsum] at h0
        have h1 : uM s b = -(σ * uM s a) := by omega
        linarith
      have huM_col : ∀ j : Fin (m' + 1), ∃ s : Fin k', uM s j ≠ 0 := by
        intro j
        by_contra hall0
        have hall0' : ∀ s : Fin k', uM s j = 0 := fun s ↦ by
          by_contra hs; exact hall0 ⟨s, hs⟩
        rcases hB_orth (fun r ↦ u r j) hall0' with ⟨μ, hμ⟩
        have hprop : colQ j = (μ 0) • ϕQ := by
          ext r; simpa [colQ, ϕQ, Cϕ] using hμ r
        exact hnot_prop j (μ 0) hprop
      let u' : Fin k' → Fin m' → ℤ := fun s i ↦ uM s (b.succAbove i)
      rcases Fin.exists_succAbove_eq hb_ne_a.symm with ⟨i₀, hi₀⟩
      have hu'_col : ∀ i : Fin m', ∃ s : Fin k', u' s i ≠ 0 :=
        fun i ↦ huM_col (b.succAbove i)
      have hu'_liQ : LinearIndependent ℚ (fun s : Fin k' ↦ fun i : Fin m' ↦ (u' s i : ℚ)) := by
        rw [Fintype.linearIndependent_iff]
        intro q hq
        have huM_zero : ∀ j : Fin (m' + 1), ∑ s : Fin k', q s * (uM s j : ℚ) = 0 := by
          intro j
          by_cases hjb : j = b
          · subst hjb
            have ha0 : ∑ s : Fin k', q s * (uM s a : ℚ) = 0 := by
              rw [← hi₀]
              have h := congrArg (fun f ↦ f i₀) hq
              simpa [u'] using h
            calc
              ∑ s : Fin k', q s * (uM s j : ℚ)
                = ((-σ : ℤ) : ℚ) * ∑ s : Fin k', q s * (uM s a : ℚ) := by
                  simp_rw [huM_ab]; push_cast; rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun s _ ↦ by ring
              _ = 0 := by rw [ha0, mul_zero]
          · rcases Fin.exists_succAbove_eq hjb with ⟨i, rfl⟩
            have h := congrArg (fun f ↦ f i) hq
            simpa [u'] using h
        have hrow_zero : ∑ r : Fin k, (∑ s : Fin k', q s * (B s r : ℚ)) •
            (fun j : Fin (m' + 1) ↦ (u r j : ℚ)) = 0 := by
          ext j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          have hj := huM_zero j
          dsimp [uM] at hj; push_cast at hj; rw [← hj]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦
            Finset.sum_congr rfl fun r _ ↦ by ring
        have hB_zero : ∑ s : Fin k', q s • (fun r : Fin k ↦ (B s r : ℚ)) = 0 := by
          ext r
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          exact Fintype.linearIndependent_iff.mp hli _ hrow_zero r
        exact Fintype.linearIndependent_iff.mp hB_liQ q hB_zero
      have hm'_le : m' ≤ k' + d := by omega
      rcases ih m' (Nat.lt_succ_self m') k' u' hm'_le hu'_liQ hu'_col with ⟨c', hc'_nz, hc'_card⟩
      let c : Fin k → ℤ := fun r ↦ ∑ s : Fin k', c' s * B s r
      have hcw_eq : ∀ j : Fin (m' + 1),
          (∑ r : Fin k, c r * u r j) = ∑ s : Fin k', c' s * uM s j := by
        intro j; dsimp [c, uM]
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦
          Finset.sum_congr rfl fun r _ ↦ by ring
      have hcb_eq : (∑ r : Fin k, c r * u r b) = (-σ) * (∑ r : Fin k, c r * u r a) := by
        rw [hcw_eq b, hcw_eq a]; simp_rw [huM_ab]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      refine ⟨c, ?_, ?_⟩
      · intro j
        by_cases hjb : j = b
        · subst hjb; rw [hcb_eq]
          have hσ_nz : -σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
          have ha_nz : (∑ r : Fin k, c r * u r a) ≠ 0 := by
            rw [hcw_eq a, ← hi₀]; exact hc'_nz i₀
          exact mul_ne_zero hσ_nz ha_nz
        · rcases Fin.exists_succAbove_eq hjb with ⟨i, rfl⟩
          rw [hcw_eq]; exact hc'_nz i
      · have himg_sub :
            Finset.univ.image (fun j : Fin (m' + 1) ↦ (∑ r : Fin k, c r * u r j).natAbs) ⊆
              Finset.univ.image (fun i : Fin m' ↦ (∑ s : Fin k', c' s * u' s i).natAbs) := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
          by_cases hjb : j = b
          · subst hjb
            refine Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, ?_⟩
            have hnat_σ : (-σ).natAbs = 1 := by dsimp [σ]; split_ifs <;> rfl
            rw [hcb_eq, Int.natAbs_mul, hnat_σ, one_mul, hcw_eq a, ← hi₀]
          · rcases Fin.exists_succAbove_eq hjb with ⟨i, rfl⟩
            refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
            rw [hcw_eq]
        exact le_trans (Finset.card_le_card himg_sub) hc'_card

/-- **Codimension-`≤ 3` Subtorus Loneliness Bound (`ML(U) ≥ 1 / 5`, `D(U) ≤ 3 / 10`)**:
every proper `k`-dimensional subtorus `U ⊆ (ℝ/ℤ)^n` with `0 < n ≤ k + 3` satisfies
`1 / 5 ≤ subtorusMaxLoneliness U` and `subtorusCenterDist U ≤ 3 / 10`
(Giri & Kravitz 2026, Lemma 3.3; Yi, Gill, Kim & Bu 2026, Lemma 11.2). -/
theorem codim_le_three_loneliness_ge_fifth {k n : ℕ} (hn : 0 < n) (hnk : n ≤ k + 3)
    {U : Set (Fin n → ℝ)} (hU : IsSubtorusOfDim k n U) (hprop : IsProperSubtorus U) :
    1 / 5 ≤ subtorusMaxLoneliness U ∧ subtorusCenterDist U ≤ 3 / 10 := by
  have hex : ∃ x ∈ U, ∀ j : Fin n, 1 / 5 ≤ distInt (x j) := by
    rcases hU with ⟨u, hli, rfl⟩
    have hcol : ∀ j : Fin n, ∃ r : Fin k, u r j ≠ 0 :=
      (isProperSubtorus_subtorusFromGenerators_iff u).mp hprop
    have hliQ : LinearIndependent ℚ (fun r : Fin k ↦ fun j : Fin n ↦ (u r j : ℚ)) := by
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro q hq r
      have hR : ∑ s : Fin k, (q s : ℝ) • (fun j : Fin n ↦ (u s j : ℝ)) = 0 := by
        ext j
        have hj := congrArg (fun f ↦ f j) hq
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
        exact_mod_cast hj
      exact Rat.cast_eq_zero.mp (hli (fun s ↦ (q s : ℝ)) hR r)
    rcases codim_le_d_coalescing 3 n k u hnk hliQ hcol with ⟨c, hc_nz, hc_card⟩
    rcases lonely_runner_le_four_distinct_abs (fun j : Fin n ↦ ∑ r : Fin k, c r * u r j)
        hc_nz hc_card with ⟨t, ht⟩
    refine ⟨fun j ↦ t * ((∑ r : Fin k, c r * u r j : ℤ) : ℝ), ?_, ht⟩
    refine ⟨fun r ↦ t * (c r : ℝ), 0, fun j ↦ ?_⟩
    push_cast
    simp [Finset.mul_sum, mul_assoc]
  have hml : 1 / 5 ≤ subtorusMaxLoneliness U :=
    (le_subtorusMaxLoneliness_iff_exists hn hU).mpr hex
  have hd : subtorusCenterDist U ≤ 3 / 10 := by
    rw [subtorusCenterDist_eq_half_sub_maxLoneliness hU]
    linarith
  exact ⟨hml, hd⟩

end TruthMines.LonelyRunnerCodimensionFour
