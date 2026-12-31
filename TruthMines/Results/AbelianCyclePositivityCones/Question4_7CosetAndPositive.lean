module

public import TruthMines.Results.AbelianCyclePositivityCones.Question4_7Half2

/-!
# Coset-Averaging Expansion and Positive Cases `k = 1, 2` of Question 4.7 (Second Half)

This file establishes:
1. The exact coset-averaging expansion `hermiteTopSymBlock_iterCup_rankOneDivisor` of
   `hermiteTopSymBlock` on `(2g - k)`-fold products of rank-`1` canonical divisors (`k ≤ g`),
   decomposing `hermiteTopSymBlock (∏_{m=0}^{2g-k-1} D_{v m})` into a nonnegative `2^{-(g - k)}`-weighted
   sum over `σ ∈ Perm (Fin (2g - k))` of rank-`1` symmetric outer products `w_σ ⊗ w_σ` weighted by
   `∏_{s=0}^{g-k-1} (det2Vec (v (σ (k + 2s))) (v (σ (k + 2s + 1))))²`.
2. The unified criterion `question4_7_secondHalf_of_realizable` deducing the full extremal-ray
   equivalence in codimension `2g - k` from cone realizability of `polySymCoeff k` rays together
   with quadratic/linear factorization of semipositive rank-`1` blocks.
3. Complete proofs of the positive cases `k = 1` (`1 ≤ g`, `question4_7_secondHalf_at_one`) and
   `k = 2` (`2 ≤ g`, `question4_7_secondHalf_at_two`, via the `c = ![1, -1]` semipositivity
   discriminant `0 ≤ B_{1,1}(α) - 4 B_{0,2}(α)`).
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AbelianCyclePositivityCones

open TruthMines.Core.AlgebraicGeometry.Hodge.PositiveCycleCones

open TruthMines.Core.AlgebraicGeometry.Hodge

/-! ### 1. `2 × 2` determinant, Boolean product summation, and double-site involutions -/

/-- Planar `2 × 2` determinant `a 0 * b 1 - a 1 * b 0` of two vectors `a, b : Fin 2 → ℝ`. -/
def det2Vec (a b : Fin 2 → ℝ) : ℝ :=
  a 0 * b 1 - a 1 * b 0

theorem det2Vec_self (a : Fin 2 → ℝ) : det2Vec a a = 0 := by
  unfold det2Vec; ring

theorem det2Vec_swap (a b : Fin 2 → ℝ) : det2Vec b a = -det2Vec a b := by
  unfold det2Vec; ring

theorem sum_bool_fun_prod :
    ∀ (d : ℕ) (F : Fin d → Bool → ℝ),
      (∑ ε : Fin d → Bool, ∏ s : Fin d, F s (ε s)) =
        ∏ s : Fin d, (F s false + F s true)
  | 0, F => by simp
  | d + 1, F => by
      let eqv : Bool × (Fin d → Bool) ≃ (Fin (d + 1) → Bool) :=
        Fin.consEquiv (fun _ => Bool)
      rw [← eqv.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
      have hterm (b : Bool) :
          (∑ ε' : Fin d → Bool, ∏ s : Fin (d + 1), F s (eqv (b, ε') s)) =
            F 0 b * ∑ ε' : Fin d → Bool, ∏ s : Fin d, F s.succ (ε' s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε' _ => ?_
        rw [Fin.prod_univ_succ]
        rfl
      rw [hterm false, hterm true, ← add_mul,
        sum_bool_fun_prod d (fun s b => F s.succ b), Fin.prod_univ_succ]
      ring

/-- Single-site index `r ↦ ⟨r.1, _⟩` (`0 ≤ r < k`) inside `Fin (2 * g - k)`. -/
def sngIdx {g k : ℕ} (hkg : k ≤ g) (r : Fin k) : Fin (2 * g - k) :=
  ⟨r.1, by omega⟩

/-- Even double-site index `s ↦ ⟨k + 2 * s.1, _⟩` (`0 ≤ s < g - k`) inside `Fin (2 * g - k)`. -/
def dblIdx0 {g k : ℕ} (hkg : k ≤ g) (s : Fin (g - k)) : Fin (2 * g - k) :=
  ⟨k + 2 * s.1, by omega⟩

/-- Odd double-site index `s ↦ ⟨k + 2 * s.1 + 1, _⟩` (`0 ≤ s < g - k`) inside `Fin (2 * g - k)`. -/
def dblIdx1 {g k : ℕ} (hkg : k ≤ g) (s : Fin (g - k)) : Fin (2 * g - k) :=
  ⟨k + 2 * s.1 + 1, by omega⟩

theorem dblIdx0_ne_dblIdx1 {g k : ℕ} (hkg : k ≤ g) (s : Fin (g - k)) :
    dblIdx0 hkg s ≠ dblIdx1 hkg s :=
  Fin.ne_of_val_ne (by dsimp [dblIdx0, dblIdx1]; omega)

theorem topSymCode_sngIdx {g k : ℕ} (hkg : k ≤ g) (S : Finset (Fin k)) (r : Fin k) :
    topSymCode hkg S (sngIdx hkg r) =
      ⟨2 * r.1 + (if r ∈ S then 0 else 1), by split_ifs <;> omega⟩ := by
  unfold topSymCode sngIdx
  dsimp only
  rw [dite_eq_left r.2]

theorem topSymCode_dblIdx0 {g k : ℕ} (hkg : k ≤ g) (S : Finset (Fin k)) (s : Fin (g - k)) :
    topSymCode hkg S (dblIdx0 hkg s) = ⟨2 * (k + s.1), by omega⟩ := by
  unfold topSymCode dblIdx0
  have hnot : ¬(k + 2 * s.1 < k) := by omega
  dsimp only
  rw [dite_eq_right hnot]
  exact Fin.ext (by dsimp; omega)

theorem topSymCode_dblIdx1 {g k : ℕ} (hkg : k ≤ g) (S : Finset (Fin k)) (s : Fin (g - k)) :
    topSymCode hkg S (dblIdx1 hkg s) = ⟨2 * (k + s.1) + 1, by omega⟩ := by
  unfold topSymCode dblIdx1
  have hnot : ¬(k + 2 * s.1 + 1 < k) := by omega
  dsimp only
  rw [dite_eq_right hnot]
  exact Fin.ext (by dsimp; omega)

theorem topSymCode_site {g k : ℕ} (hkg : k ≤ g) (S : Finset (Fin k)) (idx : Fin (2 * g - k)) :
    (topSymCode hkg S idx).1 / 2 =
      if idx.1 < k then idx.1 else k + (idx.1 - k) / 2 := by
  unfold topSymCode
  by_cases h : idx.1 < k
  · rw [dite_eq_left h, ite_eq_left h]
    dsimp only
    split_ifs <;> omega
  · rw [dite_eq_right h, ite_eq_right h]
    dsimp only
    omega

theorem prod_fin_two_mul_sub {M : Type*} [CommMonoid M] {g k : ℕ} (hkg : k ≤ g)
    (f : Fin (2 * g - k) → M) :
    (∏ idx : Fin (2 * g - k), f idx) =
      (∏ r : Fin k, f (sngIdx hkg r)) *
        (∏ s : Fin (g - k), (f (dblIdx0 hkg s) * f (dblIdx1 hkg s))) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun idx : Fin (2 * g - k) => idx.1 < k)]
  refine congrArg₂ (· * ·) ?_ ?_
  · have hinj : Function.Injective (sngIdx hkg) :=
      fun r₁ r₂ h => Fin.ext (congrArg (Fin.val : Fin (2 * g - k) → ℕ) h)
    have himg :
        Finset.univ.filter (fun idx : Fin (2 * g - k) => idx.1 < k) =
          Finset.univ.image (sngIdx hkg) := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, sngIdx]
      exact ⟨fun h => ⟨⟨idx.1, h⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ => hr ▸ r.2⟩
    rw [himg, Finset.prod_image fun r₁ _ r₂ _ h => hinj h]
  · let pairEmb (p : Fin (g - k) × Bool) : Fin (2 * g - k) :=
      if p.2 then dblIdx1 hkg p.1 else dblIdx0 hkg p.1
    have hinj : Function.Injective pairEmb := by
      rintro ⟨s₁, b₁⟩ ⟨s₂, b₂⟩ h
      have hv := congrArg (Fin.val : Fin (2 * g - k) → ℕ) h
      cases b₁ <;> cases b₂
      · change k + 2 * s₁.1 = k + 2 * s₂.1 at hv
        exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
      · change k + 2 * s₁.1 = k + 2 * s₂.1 + 1 at hv
        exfalso; omega
      · change k + 2 * s₁.1 + 1 = k + 2 * s₂.1 at hv
        exfalso; omega
      · change k + 2 * s₁.1 + 1 = k + 2 * s₂.1 + 1 at hv
        exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
    have himg :
        Finset.univ.filter (fun idx : Fin (2 * g - k) => ¬(idx.1 < k)) =
          Finset.univ.image pairEmb := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun h => ?_, fun ⟨⟨s, b⟩, hEq⟩ => ?_⟩
      · let s : Fin (g - k) := ⟨(idx.1 - k) / 2, by omega⟩
        by_cases hm : (idx.1 - k) % 2 = 0
        · exact ⟨(s, false), Fin.ext (by dsimp [pairEmb, dblIdx0, s]; omega)⟩
        · exact ⟨(s, true), Fin.ext (by dsimp [pairEmb, dblIdx1, s]; omega)⟩
      · rw [← hEq]
        cases b <;> (dsimp [pairEmb, dblIdx0, dblIdx1]; omega)
    rw [himg, Finset.prod_image fun p₁ _ p₂ _ h => hinj h,
      Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [Fintype.prod_bool]
    dsimp [pairEmb]
    exact mul_comm _ _

/-- Underlying involution swapping `(dblIdx0 s, dblIdx1 s)` whenever `ε s = true`. -/
def dblFlipFun {g k : ℕ} (hkg : k ≤ g) (ε : Fin (g - k) → Bool) (idx : Fin (2 * g - k)) :
    Fin (2 * g - k) :=
  if _h : idx.1 < k then idx
  else
    let s : Fin (g - k) := ⟨(idx.1 - k) / 2, by omega⟩
    if ε s then
      if (idx.1 - k) % 2 = 0 then dblIdx1 hkg s else dblIdx0 hkg s
    else idx

theorem dblFlipFun_involutive {g k : ℕ} (hkg : k ≤ g) (ε : Fin (g - k) → Bool) :
    Function.Involutive (dblFlipFun hkg ε) := by
  intro idx
  by_cases h : idx.1 < k
  · have h1 : dblFlipFun hkg ε idx = idx := by unfold dblFlipFun; exact dite_eq_left h
    rw [h1, h1]
  · let s : Fin (g - k) := ⟨(idx.1 - k) / 2, by omega⟩
    by_cases hε : ε s = true
    · by_cases hm : (idx.1 - k) % 2 = 0
      · have h1 : dblFlipFun hkg ε idx = dblIdx1 hkg s := by
          unfold dblFlipFun
          rw [dite_eq_right h]
          change (if ε s = true then _ else _) = _
          rw [ite_eq_left hε, ite_eq_left hm]
        rw [h1]
        unfold dblFlipFun
        have hnot1 : ¬((dblIdx1 hkg s).1 < k) := by dsimp [dblIdx1]; omega
        rw [dite_eq_right hnot1]
        have hs1 : (⟨((dblIdx1 hkg s).1 - k) / 2, by omega⟩ : Fin (g - k)) = s :=
          Fin.ext (by dsimp [dblIdx1]; omega)
        have hm1 : ¬(((dblIdx1 hkg s).1 - k) % 2 = 0) := by dsimp [dblIdx1]; omega
        change (if ε ⟨((dblIdx1 hkg s).1 - k) / 2, _⟩ = true then _ else _) = idx
        rw [hs1, ite_eq_left hε, ite_eq_right hm1]
        exact Fin.ext (by dsimp [dblIdx0, s]; omega)
      · have h1 : dblFlipFun hkg ε idx = dblIdx0 hkg s := by
          unfold dblFlipFun
          rw [dite_eq_right h]
          change (if ε s = true then _ else _) = _
          rw [ite_eq_left hε, ite_eq_right hm]
        rw [h1]
        unfold dblFlipFun
        have hnot0 : ¬((dblIdx0 hkg s).1 < k) := by dsimp [dblIdx0]; omega
        rw [dite_eq_right hnot0]
        have hs0 : (⟨((dblIdx0 hkg s).1 - k) / 2, by omega⟩ : Fin (g - k)) = s :=
          Fin.ext (by dsimp [dblIdx0]; omega)
        have hm0 : ((dblIdx0 hkg s).1 - k) % 2 = 0 := by dsimp [dblIdx0]; omega
        change (if ε ⟨((dblIdx0 hkg s).1 - k) / 2, _⟩ = true then _ else _) = idx
        rw [hs0, ite_eq_left hε, ite_eq_left hm0]
        exact Fin.ext (by dsimp [dblIdx1, s]; omega)
    · have h1 : dblFlipFun hkg ε idx = idx := by
        unfold dblFlipFun
        rw [dite_eq_right h]
        exact ite_eq_right hε
      rw [h1, h1]

/-- Elementary abelian subgroup `2^{g - k}` of disjoint double-site transpositions on
`Fin (2 * g - k)`. -/
def dblFlipPerm {g k : ℕ} (hkg : k ≤ g) (ε : Fin (g - k) → Bool) :
    Equiv.Perm (Fin (2 * g - k)) where
  toFun := dblFlipFun hkg ε
  invFun := dblFlipFun hkg ε
  left_inv := dblFlipFun_involutive hkg ε
  right_inv := dblFlipFun_involutive hkg ε

theorem dblFlipPerm_sngIdx {g k : ℕ} (hkg : k ≤ g) (ε : Fin (g - k) → Bool) (r : Fin k) :
    dblFlipPerm hkg ε (sngIdx hkg r) = sngIdx hkg r := by
  change dblFlipFun hkg ε (sngIdx hkg r) = _
  unfold dblFlipFun sngIdx
  exact dite_eq_left r.2

theorem dblFlipPerm_dblIdx0 {g k : ℕ} (hkg : k ≤ g) (ε : Fin (g - k) → Bool)
    (s : Fin (g - k)) :
    dblFlipPerm hkg ε (dblIdx0 hkg s) =
      if ε s then dblIdx1 hkg s else dblIdx0 hkg s := by
  change dblFlipFun hkg ε (dblIdx0 hkg s) = _
  unfold dblFlipFun
  have hnot : ¬((dblIdx0 hkg s).1 < k) := by dsimp [dblIdx0]; omega
  rw [dite_eq_right hnot]
  have hs : (⟨((dblIdx0 hkg s).1 - k) / 2, by omega⟩ : Fin (g - k)) = s :=
    Fin.ext (by dsimp [dblIdx0]; omega)
  have hm : ((dblIdx0 hkg s).1 - k) % 2 = 0 := by dsimp [dblIdx0]; omega
  change (if ε ⟨((dblIdx0 hkg s).1 - k) / 2, _⟩ = true then _ else _) = _
  rw [hs]
  by_cases hε : ε s = true <;> simp [hε, hm]

theorem dblFlipPerm_dblIdx1 {g k : ℕ} (hkg : k ≤ g) (ε : Fin (g - k) → Bool)
    (s : Fin (g - k)) :
    dblFlipPerm hkg ε (dblIdx1 hkg s) =
      if ε s then dblIdx0 hkg s else dblIdx1 hkg s := by
  change dblFlipFun hkg ε (dblIdx1 hkg s) = _
  unfold dblFlipFun
  have hnot : ¬((dblIdx1 hkg s).1 < k) := by dsimp [dblIdx1]; omega
  rw [dite_eq_right hnot]
  have hs : (⟨((dblIdx1 hkg s).1 - k) / 2, by omega⟩ : Fin (g - k)) = s :=
    Fin.ext (by dsimp [dblIdx1]; omega)
  have hm : ¬(((dblIdx1 hkg s).1 - k) % 2 = 0) := by dsimp [dblIdx1]; omega
  change (if ε ⟨((dblIdx1 hkg s).1 - k) / 2, _⟩ = true then _ else _) = _
  rw [hs]
  by_cases hε : ε s = true <;> simp [hε, hm]

theorem dblFlipPerm_injective {g k : ℕ} (hkg : k ≤ g) :
    Function.Injective (dblFlipPerm hkg) := by
  intro ε₁ ε₂ hEq
  funext s
  have h0 := congrArg (fun ρ : Equiv.Perm (Fin (2 * g - k)) => ρ (dblIdx0 hkg s)) hEq
  rw [dblFlipPerm_dblIdx0, dblFlipPerm_dblIdx0] at h0
  have hne := dblIdx0_ne_dblIdx1 hkg s
  cases h1 : ε₁ s <;> cases h2 : ε₂ s
  · rfl
  · rw [h1, h2] at h0; simp at h0; exact False.elim (hne h0)
  · rw [h1, h2] at h0; simp at h0; exact False.elim (hne h0.symm)
  · rfl

theorem sign_dblFlipPerm {g k : ℕ} (hkg : k ≤ g) (ε : Fin (g - k) → Bool) :
    ((Equiv.Perm.sign (dblFlipPerm hkg ε) : ℤ) : ℝ) =
      ∏ s : Fin (g - k), (if ε s then (-1 : ℝ) else 1) := by
  have hset :
      ∀ A : Finset (Fin (g - k)),
        ((Equiv.Perm.sign (dblFlipPerm hkg (fun s => decide (s ∈ A))) : ℤ) : ℝ) =
          ∏ s : Fin (g - k), (if decide (s ∈ A) then (-1 : ℝ) else 1) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
        have hid : dblFlipPerm hkg (fun _ => false) = 1 := by
          ext idx
          change (dblFlipFun hkg (fun _ => false) idx).1 = idx.1
          unfold dblFlipFun
          by_cases hk : idx.1 < k <;> simp [hk]
        simp [hid]
    | @insert s₀ A hs₀ ih =>
        have hmul :
            dblFlipPerm hkg (fun s => decide (s ∈ insert s₀ A)) =
              Equiv.swap (dblIdx0 hkg s₀) (dblIdx1 hkg s₀) *
                dblFlipPerm hkg (fun s => decide (s ∈ A)) := by
          refine Equiv.ext fun idx => ?_
          rw [Equiv.Perm.coe_mul, Function.comp_apply]
          by_cases hk_lt : idx.1 < k
          · have hidx_eq : idx = sngIdx hkg ⟨idx.1, hk_lt⟩ := Fin.ext rfl
            rw [hidx_eq, dblFlipPerm_sngIdx, dblFlipPerm_sngIdx]
            have hne0 : sngIdx hkg ⟨idx.1, hk_lt⟩ ≠ dblIdx0 hkg s₀ :=
              Fin.ne_of_val_ne (by dsimp [sngIdx, dblIdx0]; omega)
            have hne1 : sngIdx hkg ⟨idx.1, hk_lt⟩ ≠ dblIdx1 hkg s₀ :=
              Fin.ne_of_val_ne (by dsimp [sngIdx, dblIdx1]; omega)
            exact (Equiv.swap_apply_of_ne_of_ne hne0 hne1).symm
          · let s : Fin (g - k) := ⟨(idx.1 - k) / 2, by omega⟩
            have hidx_or : idx = dblIdx0 hkg s ∨ idx = dblIdx1 hkg s := by
              by_cases hm : (idx.1 - k) % 2 = 0
              · exact Or.inl (Fin.ext (by dsimp [dblIdx0, s]; omega))
              · exact Or.inr (Fin.ext (by dsimp [dblIdx1, s]; omega))
            by_cases hs : s = s₀
            · rcases hidx_or with hidx_eq | hidx_eq
              · rw [hidx_eq, hs, dblFlipPerm_dblIdx0, dblFlipPerm_dblIdx0]
                simp [hs₀]
              · rw [hidx_eq, hs, dblFlipPerm_dblIdx1, dblFlipPerm_dblIdx1]
                simp [hs₀]
            · have hne00 : dblIdx0 hkg s ≠ dblIdx0 hkg s₀ :=
                Fin.ne_of_val_ne (by have := fun h => hs (Fin.ext h); dsimp [dblIdx0]; omega)
              have hne01 : dblIdx0 hkg s ≠ dblIdx1 hkg s₀ :=
                Fin.ne_of_val_ne (by dsimp [dblIdx0, dblIdx1]; omega)
              have hne10 : dblIdx1 hkg s ≠ dblIdx0 hkg s₀ :=
                Fin.ne_of_val_ne (by dsimp [dblIdx0, dblIdx1]; omega)
              have hne11 : dblIdx1 hkg s ≠ dblIdx1 hkg s₀ :=
                Fin.ne_of_val_ne (by have := fun h => hs (Fin.ext h); dsimp [dblIdx1]; omega)
              rcases hidx_or with hidx_eq | hidx_eq
              · rw [hidx_eq, dblFlipPerm_dblIdx0, dblFlipPerm_dblIdx0]
                simp only [Finset.mem_insert, hs, false_or]
                by_cases hmem : s ∈ A <;>
                  simp [hmem, Equiv.swap_apply_of_ne_of_ne, hne00, hne01, hne10, hne11]
              · rw [hidx_eq, dblFlipPerm_dblIdx1, dblFlipPerm_dblIdx1]
                simp only [Finset.mem_insert, hs, false_or]
                by_cases hmem : s ∈ A <;>
                  simp [hmem, Equiv.swap_apply_of_ne_of_ne, hne00, hne01, hne10, hne11]
        rw [hmul, map_mul, Equiv.Perm.sign_swap (dblIdx0_ne_dblIdx1 hkg s₀)]
        simp only [Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg,
          Int.cast_one, ih]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
        conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
        have hrest :
            (∏ s ∈ Finset.univ.erase s₀, (if decide (s ∈ A) then (-1 : ℝ) else 1)) =
              ∏ s ∈ Finset.univ.erase s₀, (if decide (s ∈ insert s₀ A) then (-1 : ℝ) else 1) := by
          refine Finset.prod_congr rfl fun s hs => ?_
          have hne : s ≠ s₀ := (Finset.mem_erase.mp hs).1
          simp [hne]
        rw [hrest]
        simp [hs₀]
  let A₀ : Finset (Fin (g - k)) := Finset.univ.filter (fun s => ε s = true)
  have hε_eq : (fun s => decide (s ∈ A₀)) = ε := by
    funext s; simp [A₀]
  have h := hset A₀
  have hL : dblFlipPerm hkg (fun s => decide (s ∈ A₀)) = dblFlipPerm hkg ε :=
    congrArg (dblFlipPerm hkg) hε_eq
  have hR : (∏ s : Fin (g - k), if decide (s ∈ A₀) then (-1 : ℝ) else 1) =
      ∏ s : Fin (g - k), if ε s then (-1 : ℝ) else 1 :=
    Finset.prod_congr rfl fun s _ => by rw [congrFun hε_eq s]
  rw [← hL, ← hR]
  exact h

/-! ### 2. Coset-averaging expansion `hermiteTopSymBlock_iterCup_rankOneDivisor` -/

private theorem h11Form_rankOneDivisor_vecOfCode
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (a : Fin 2 → ℝ) (c₁ c₂ : Fin (2 * g)) :
    h11Form (powerLattice L 2) (rankOneDivisor L R 2 a)
      (vecOfCode u c₁) (vecOfCode u c₂) =
      if c₁.1 / 2 = c₂.1 / 2 then
        ((a ⟨c₁.1 % 2, Nat.mod_lt _ (by decide)⟩ *
          a ⟨c₂.1 % 2, Nat.mod_lt _ (by decide)⟩ : ℝ) : ℂ)
      else 0 := by
  have hSymm : Matrix.IsSymm (fun p q : Fin 2 => a p * a q) := by
    ext p q; change a q * a p = a p * a q; ring
  unfold rankOneDivisor
  rw [h11Form_divisorOfSymMatrix L R u hu 2 _ hSymm]
  let p₁ : Fin 2 := ⟨c₁.1 % 2, Nat.mod_lt _ (by decide)⟩
  let p₂ : Fin 2 := ⟨c₂.1 % 2, Nat.mod_lt _ (by decide)⟩
  let s₁ : Fin g := ⟨c₁.1 / 2, by omega⟩
  let s₂ : Fin g := ⟨c₂.1 / 2, by omega⟩
  have hfh (p q : Fin 2) :
      factorHerm u (vecOfCode u c₁ p) (vecOfCode u c₂ q) =
        if c₁.1 / 2 = c₂.1 / 2 ∧ p = p₁ ∧ q = p₂ then 1 else 0 := by
    unfold vecOfCode
    change factorHerm u ((Pi.single p₁ (u s₁) : Fin 2 → V) p)
      ((Pi.single p₂ (u s₂) : Fin 2 → V) q) = _
    by_cases hp : p = p₁
    · subst hp
      by_cases hq : q = p₂
      · subst hq
        simp only [Pi.single_eq_same, factorHerm_basis, and_self, and_true]
        have hiff : s₁ = s₂ ↔ c₁.1 / 2 = c₂.1 / 2 := Fin.ext_iff
        by_cases hs : c₁.1 / 2 = c₂.1 / 2
        · rw [ite_eq_left (hiff.mpr hs), ite_eq_left hs]
        · rw [ite_eq_right (fun h => hs (hiff.mp h)), ite_eq_right hs]
      · simp [factorHerm_zero_right, hq]
    · simp [factorHerm_zero_left, hp]
  simp_rw [hfh]
  by_cases hs : c₁.1 / 2 = c₂.1 / 2
  · rw [ite_eq_left hs]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hp1 : p₁ = 0 ∨ p₁ = 1 := by
      by_cases h : c₁.1 % 2 = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by dsimp [p₁]; omega))
    have hp2 : p₂ = 0 ∨ p₂ = 1 := by
      by_cases h : c₂.1 % 2 = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by dsimp [p₂]; omega))
    change _ = ((a p₁ * a p₂ : ℝ) : ℂ)
    rcases hp1 with hp1 | hp1 <;> rcases hp2 with hp2 | hp2 <;>
      simp [hp1, hp2, hs, Complex.ofReal_mul]
  · simp [hs]

private theorem mem_image_dblFlipPerm_of_site_eq {g k : ℕ} (hkg : k ≤ g)
    (S T : Finset (Fin k)) (ρ : Equiv.Perm (Fin (2 * g - k)))
    (hsite : ∀ idx : Fin (2 * g - k),
      (topSymCode hkg S idx).1 / 2 = (topSymCode hkg T (ρ idx)).1 / 2) :
    ρ ∈ Finset.univ.image (dblFlipPerm hkg) := by
  let ε : Fin (g - k) → Bool := fun s => decide (ρ (dblIdx0 hkg s) = dblIdx1 hkg s)
  refine Finset.mem_image.mpr ⟨ε, Finset.mem_univ ε, ?_⟩
  have hsite_iff_dbl (s : Fin (g - k)) (y : Fin (2 * g - k)) :
      (topSymCode hkg T y).1 / 2 = k + s.1 ↔
        (y = dblIdx0 hkg s ∨ y = dblIdx1 hkg s) := by
    rw [topSymCode_site]
    by_cases hy : y.1 < k
    · rw [ite_eq_left hy]
      refine ⟨fun h => False.elim (by omega), fun hor => ?_⟩
      rcases hor with rfl | rfl <;> (dsimp [dblIdx0, dblIdx1] at hy; omega)
    · rw [ite_eq_right hy]
      refine ⟨fun h => ?_, fun hor => ?_⟩
      · by_cases hm : (y.1 - k) % 2 = 0
        · exact Or.inl (Fin.ext (by dsimp [dblIdx0]; omega))
        · exact Or.inr (Fin.ext (by dsimp [dblIdx1]; omega))
      · rcases hor with rfl | rfl <;> (dsimp [dblIdx0, dblIdx1]; omega)
  refine Equiv.ext fun idx => ?_
  by_cases h : idx.1 < k
  · have hidx_sng : idx = sngIdx hkg ⟨idx.1, h⟩ := Fin.ext rfl
    rw [hidx_sng, dblFlipPerm_sngIdx]
    have hs := hsite idx
    rw [topSymCode_site, ite_eq_left h, topSymCode_site] at hs
    by_cases hρ : (ρ idx).1 < k
    · rw [ite_eq_left hρ] at hs
      rw [← hidx_sng]
      exact Fin.ext hs
    · rw [ite_eq_right hρ] at hs
      omega
  · let s : Fin (g - k) := ⟨(idx.1 - k) / 2, by omega⟩
    have h0_in : ρ (dblIdx0 hkg s) = dblIdx0 hkg s ∨ ρ (dblIdx0 hkg s) = dblIdx1 hkg s := by
      apply (hsite_iff_dbl s _).mp
      rw [← hsite (dblIdx0 hkg s), topSymCode_dblIdx0]
      dsimp; omega
    have h1_in : ρ (dblIdx1 hkg s) = dblIdx0 hkg s ∨ ρ (dblIdx1 hkg s) = dblIdx1 hkg s := by
      apply (hsite_iff_dbl s _).mp
      rw [← hsite (dblIdx1 hkg s), topSymCode_dblIdx1]
      dsimp; omega
    have hne01 : ρ (dblIdx0 hkg s) ≠ ρ (dblIdx1 hkg s) :=
      fun hEq => dblIdx0_ne_dblIdx1 hkg s (ρ.injective hEq)
    have hidx_or : idx = dblIdx0 hkg s ∨ idx = dblIdx1 hkg s := by
      by_cases hm : (idx.1 - k) % 2 = 0
      · exact Or.inl (Fin.ext (by dsimp [dblIdx0, s]; omega))
      · exact Or.inr (Fin.ext (by dsimp [dblIdx1, s]; omega))
    rcases hidx_or with hidx_eq | hidx_eq
    · rw [hidx_eq, dblFlipPerm_dblIdx0]
      rcases h0_in with h0 | h0
      · simp [ε, h0, dblIdx0_ne_dblIdx1 hkg s]
      · simp [ε, h0]
    · rw [hidx_eq, dblFlipPerm_dblIdx1]
      rcases h0_in with h0 | h0 <;> rcases h1_in with h1 | h1
      · exact False.elim (hne01 (h0.trans h1.symm))
      · have hnot : ¬(ρ (dblIdx0 hkg s) = dblIdx1 hkg s) := by
          rw [h0]; exact dblIdx0_ne_dblIdx1 hkg s
        simp [ε, hnot, h1]
      · simp [ε, h0, h1]
      · exact False.elim (hne01 (h0.trans h1.symm))

/-- **Coset-Averaging Rank-`1` Expansion of `hermiteTopSymBlock` on Divisor Products**:
For `k ≤ g` and any `(2g - k)` vectors `v 0, ..., v (2g - k - 1) ∈ ℝ²`,
`hermiteTopSymBlock L hkg u (∏_{m=0}^{2g - k - 1} rankOneDivisor (v m))` is the `2^{-(g - k)}`-weighted
sum over `σ ∈ Perm (Fin (2g - k))` of `(∏_{s < g - k} (det2Vec (v (σ (dblIdx0 s))) (v (σ (dblIdx1 s))))²) • (w_σ ⊗ w_σ)`,
where `w_σ = polySymCoeff k (fun r => v (σ (sngIdx r)))`. -/
theorem hermiteTopSymBlock_iterCup_rankOneDivisor
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (v : Fin (2 * g - k) → Fin 2 → ℝ) (i j : Fin (k + 1)) :
    hermiteTopSymBlock L hkg u
      (torusIterCupProduct (powerLattice L 2) (2 * g - k)
        (fun m => rankOneDivisor L R 2 (v m))) i j =
      ((2 : ℝ) ^ (g - k))⁻¹ *
        ∑ σ : Equiv.Perm (Fin (2 * g - k)),
          (∏ s : Fin (g - k),
            (det2Vec (v (σ (dblIdx0 hkg s))) (v (σ (dblIdx1 hkg s)))) ^ 2) *
          polySymCoeff k (fun r => v (σ (sngIdx hkg r))) i *
          polySymCoeff k (fun r => v (σ (sngIdx hkg r))) j := by
  have hspan (m : Fin (2 * g - k)) :
      rankOneDivisor L R 2 (v m) ∈ elem11Span (powerLattice L 2) :=
    canonicalDivisor_mem_elem11Span L R hB
      (divisorOfSymMatrix_mem_canonicalDivisorSpace L R 2 _)
  let asymWt (σ : Equiv.Perm (Fin (2 * g - k))) : ℝ :=
    ∏ s : Fin (g - k),
      v (σ (dblIdx0 hkg s)) 0 * v (σ (dblIdx1 hkg s)) 1 *
        det2Vec (v (σ (dblIdx0 hkg s))) (v (σ (dblIdx1 hkg s)))
  have hpair (S T : Finset (Fin k)) :
      iterPairContraction (2 * g - k)
        (topSymTupleForSubset hkg u S) (topSymTupleForSubset hkg u T)
        ((torusDeRhamEquiv (powerLattice L 2) (2 * (2 * g - k))).symm
          (torusIterCupProduct (powerLattice L 2) (2 * g - k)
            (fun m => rankOneDivisor L R 2 (v m)))) =
      ((∑ σ : Equiv.Perm (Fin (2 * g - k)),
        (∏ r : Fin k,
          (if r ∈ S then v (σ (sngIdx hkg r)) 0 else v (σ (sngIdx hkg r)) 1) *
            (if r ∈ T then v (σ (sngIdx hkg r)) 0 else v (σ (sngIdx hkg r)) 1)) *
          asymWt σ : ℝ) : ℂ) := by
    have hS : topSymTupleForSubset hkg u S = fun idx => vecOfCode u (topSymCode hkg S idx) :=
      funext fun idx => (vecOfCode_topSymCode hkg u S idx).symm
    have hT : topSymTupleForSubset hkg u T = fun idx => vecOfCode u (topSymCode hkg T idx) :=
      funext fun idx => (vecOfCode_topSymCode hkg u T idx).symm
    rw [hS, hT]
    have hcup := iterPairContraction_iterCup_of_elem11Span (powerLattice L 2) (2 * g - k)
      (fun m => rankOneDivisor L R 2 (v m)) hspan
      (fun idx => vecOfCode u (topSymCode hkg S idx))
      (fun idx => vecOfCode u (topSymCode hkg T idx))
    let invEqv : Equiv.Perm (Fin (2 * g - k)) ≃ Equiv.Perm (Fin (2 * g - k)) :=
      { toFun := fun π => π⁻¹, invFun := fun π => π⁻¹,
        left_inv := inv_inv, right_inv := inv_inv }
    rw [hcup, ← invEqv.sum_comp, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    let mulR : Equiv.Perm (Fin (2 * g - k)) ≃ Equiv.Perm (Fin (2 * g - k)) :=
      { toFun := fun ρ => ρ * σ⁻¹, invFun := fun ρ => ρ * σ,
        left_inv := fun ρ => by simp, right_inv := fun ρ => by simp }
    rw [← mulR.sum_comp]
    have hrew_rho (ρ : Equiv.Perm (Fin (2 * g - k))) :
        (Equiv.Perm.sign (invEqv σ) : ℤ) • (Equiv.Perm.sign (mulR ρ) : ℤ) •
          (∏ n : Fin (2 * g - k),
            h11Form (powerLattice L 2) (rankOneDivisor L R 2 (v n))
              (vecOfCode u (topSymCode hkg S (invEqv σ n)))
              (vecOfCode u (topSymCode hkg T (mulR ρ n)))) =
        (Equiv.Perm.sign ρ : ℤ) •
          (∏ idx : Fin (2 * g - k),
            h11Form (powerLattice L 2) (rankOneDivisor L R 2 (v (σ idx)))
              (vecOfCode u (topSymCode hkg S idx))
              (vecOfCode u (topSymCode hkg T (ρ idx)))) := by
      have hinv_eq : invEqv σ = σ⁻¹ := rfl
      have hmul_eq : mulR ρ = ρ * σ⁻¹ := rfl
      rw [hinv_eq, hmul_eq]
      have hsign : (Equiv.Perm.sign σ⁻¹ : ℤ) * (Equiv.Perm.sign (ρ * σ⁻¹) : ℤ) =
          (Equiv.Perm.sign ρ : ℤ) := by
        rw [map_mul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ⁻¹) with h | h <;> simp [h]
      rw [smul_smul, hsign]
      congr 1
      rw [← Equiv.prod_comp σ]
      refine Finset.prod_congr rfl fun idx _ => ?_
      have hinv : σ⁻¹ (σ idx) = idx := σ.symm_apply_apply idx
      have hmul_inv : (ρ * σ⁻¹) (σ idx) = ρ idx := by
        change ρ (σ⁻¹ (σ idx)) = ρ idx; rw [hinv]
      rw [hinv, hmul_inv]
    rw [Finset.sum_congr rfl fun ρ _ => hrew_rho ρ]
    have hsub_zero :
        (∑ ρ : Equiv.Perm (Fin (2 * g - k)),
          (Equiv.Perm.sign ρ : ℤ) •
            (∏ idx : Fin (2 * g - k),
              h11Form (powerLattice L 2) (rankOneDivisor L R 2 (v (σ idx)))
                (vecOfCode u (topSymCode hkg S idx))
                (vecOfCode u (topSymCode hkg T (ρ idx))))) =
        ∑ ρ ∈ Finset.univ.image (dblFlipPerm hkg),
          (Equiv.Perm.sign ρ : ℤ) •
            (∏ idx : Fin (2 * g - k),
              h11Form (powerLattice L 2) (rankOneDivisor L R 2 (v (σ idx)))
                (vecOfCode u (topSymCode hkg S idx))
                (vecOfCode u (topSymCode hkg T (ρ idx)))) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ρ _ hnot => ?_
      have hex_ne : ∃ idx : Fin (2 * g - k),
          (topSymCode hkg S idx).1 / 2 ≠ (topSymCode hkg T (ρ idx)).1 / 2 := by
        by_contra hall
        push Not at hall
        exact hnot (mem_image_dblFlipPerm_of_site_eq hkg S T ρ hall)
      obtain ⟨idx₀, hidx₀⟩ := hex_ne
      have hp0 :
          (∏ idx : Fin (2 * g - k),
            h11Form (powerLattice L 2) (rankOneDivisor L R 2 (v (σ idx)))
              (vecOfCode u (topSymCode hkg S idx))
              (vecOfCode u (topSymCode hkg T (ρ idx)))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ idx₀)
          (by rw [h11Form_rankOneDivisor_vecOfCode L R u hu, ite_eq_right hidx₀])
      rw [hp0, smul_zero]
    rw [hsub_zero, Finset.sum_image fun ε₁ _ ε₂ _ h => dblFlipPerm_injective hkg h]
    have hper_eps (ε : Fin (g - k) → Bool) :
        (Equiv.Perm.sign (dblFlipPerm hkg ε) : ℤ) •
          (∏ idx : Fin (2 * g - k),
            h11Form (powerLattice L 2) (rankOneDivisor L R 2 (v (σ idx)))
              (vecOfCode u (topSymCode hkg S idx))
              (vecOfCode u (topSymCode hkg T (dblFlipPerm hkg ε idx)))) =
        (((∏ r : Fin k,
            (if r ∈ S then v (σ (sngIdx hkg r)) 0 else v (σ (sngIdx hkg r)) 1) *
              (if r ∈ T then v (σ (sngIdx hkg r)) 0 else v (σ (sngIdx hkg r)) 1)) *
          ∏ s : Fin (g - k),
            (if ε s then
              -(v (σ (dblIdx0 hkg s)) 0 * v (σ (dblIdx0 hkg s)) 1 *
                (v (σ (dblIdx1 hkg s)) 1 * v (σ (dblIdx1 hkg s)) 0))
             else
              v (σ (dblIdx0 hkg s)) 0 * v (σ (dblIdx0 hkg s)) 0 *
                (v (σ (dblIdx1 hkg s)) 1 * v (σ (dblIdx1 hkg s)) 1)) : ℝ) : ℂ) := by
      rw [prod_fin_two_mul_sub hkg]
      have hsng :
          (∏ r : Fin k,
            h11Form (powerLattice L 2) (rankOneDivisor L R 2 (v (σ (sngIdx hkg r))))
              (vecOfCode u (topSymCode hkg S (sngIdx hkg r)))
              (vecOfCode u (topSymCode hkg T (dblFlipPerm hkg ε (sngIdx hkg r))))) =
          ((∏ r : Fin k,
            (if r ∈ S then v (σ (sngIdx hkg r)) 0 else v (σ (sngIdx hkg r)) 1) *
              (if r ∈ T then v (σ (sngIdx hkg r)) 0 else v (σ (sngIdx hkg r)) 1) : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [dblFlipPerm_sngIdx, h11Form_rankOneDivisor_vecOfCode L R u hu,
          topSymCode_sngIdx, topSymCode_sngIdx]
        have hm0 : (⟨(2 * r.1 + 0) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 :=
          Fin.ext (by dsimp; omega)
        have hm1 : (⟨(2 * r.1 + 1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 :=
          Fin.ext (by dsimp; omega)
        by_cases hS_r : r ∈ S <;> by_cases hT_r : r ∈ T
        · simp only [hS_r, hT_r, ↓reduceIte]
          rw [hm0]
        · simp only [hS_r, hT_r, ↓reduceIte]
          have hd : (2 * r.1 + 0) / 2 = (2 * r.1 + 1) / 2 := by omega
          rw [ite_eq_left hd, hm0, hm1]
        · simp only [hS_r, hT_r, ↓reduceIte]
          have hd : (2 * r.1 + 1) / 2 = (2 * r.1 + 0) / 2 := by omega
          rw [ite_eq_left hd, hm1, hm0]
        · simp only [hS_r, hT_r, ↓reduceIte]
          rw [hm1]
      have hdbl :
          (∏ s : Fin (g - k),
            (h11Form (powerLattice L 2) (rankOneDivisor L R 2 (v (σ (dblIdx0 hkg s))))
              (vecOfCode u (topSymCode hkg S (dblIdx0 hkg s)))
              (vecOfCode u (topSymCode hkg T (dblFlipPerm hkg ε (dblIdx0 hkg s)))) *
            h11Form (powerLattice L 2) (rankOneDivisor L R 2 (v (σ (dblIdx1 hkg s))))
              (vecOfCode u (topSymCode hkg S (dblIdx1 hkg s)))
              (vecOfCode u (topSymCode hkg T (dblFlipPerm hkg ε (dblIdx1 hkg s)))))) =
          ((∏ s : Fin (g - k),
            (if ε s then
              v (σ (dblIdx0 hkg s)) 0 * v (σ (dblIdx0 hkg s)) 1 *
                (v (σ (dblIdx1 hkg s)) 1 * v (σ (dblIdx1 hkg s)) 0)
             else
              v (σ (dblIdx0 hkg s)) 0 * v (σ (dblIdx0 hkg s)) 0 *
                (v (σ (dblIdx1 hkg s)) 1 * v (σ (dblIdx1 hkg s)) 1)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun s _ => ?_
        rw [dblFlipPerm_dblIdx0, dblFlipPerm_dblIdx1,
          h11Form_rankOneDivisor_vecOfCode L R u hu,
          h11Form_rankOneDivisor_vecOfCode L R u hu]
        have hm0 : (⟨(2 * (k + s.1)) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 :=
          Fin.ext (by dsimp; omega)
        have hm1 : (⟨(2 * (k + s.1) + 1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 :=
          Fin.ext (by dsimp; omega)
        have hd01 : (2 * (k + s.1)) / 2 = (2 * (k + s.1) + 1) / 2 := by omega
        cases ε s
        · simp only [Bool.false_eq_true, ↓reduceIte, topSymCode_dblIdx0, topSymCode_dblIdx1]
          rw [hm0, hm1]
          push_cast; ring
        · simp only [↓reduceIte, topSymCode_dblIdx0, topSymCode_dblIdx1]
          rw [ite_eq_left hd01, ite_eq_left hd01.symm, hm0, hm1]
          push_cast; ring
      rw [hsng, hdbl]
      have hsmul_eq :
          ∀ (z : ℤ) (x : ℝ), (z • (x : ℂ)) = (((z : ℝ) * x : ℝ) : ℂ) := by
        intro z x; simp [zsmul_eq_mul]
      rw [← Complex.ofReal_mul, hsmul_eq, sign_dblFlipPerm hkg ε]
      congr 1
      calc
        (∏ s : Fin (g - k), if ε s then (-1 : ℝ) else 1) *
            ((∏ r : Fin k,
              (if r ∈ S then v (σ (sngIdx hkg r)) 0 else v (σ (sngIdx hkg r)) 1) *
                (if r ∈ T then v (σ (sngIdx hkg r)) 0 else v (σ (sngIdx hkg r)) 1)) *
            ∏ s : Fin (g - k),
              if ε s then
                v (σ (dblIdx0 hkg s)) 0 * v (σ (dblIdx0 hkg s)) 1 *
                  (v (σ (dblIdx1 hkg s)) 1 * v (σ (dblIdx1 hkg s)) 0)
              else
                v (σ (dblIdx0 hkg s)) 0 * v (σ (dblIdx0 hkg s)) 0 *
                  (v (σ (dblIdx1 hkg s)) 1 * v (σ (dblIdx1 hkg s)) 1)) =
          (∏ r : Fin k,
            (if r ∈ S then v (σ (sngIdx hkg r)) 0 else v (σ (sngIdx hkg r)) 1) *
              (if r ∈ T then v (σ (sngIdx hkg r)) 0 else v (σ (sngIdx hkg r)) 1)) *
            ((∏ s : Fin (g - k), if ε s then (-1 : ℝ) else 1) *
              ∏ s : Fin (g - k),
                if ε s then
                  v (σ (dblIdx0 hkg s)) 0 * v (σ (dblIdx0 hkg s)) 1 *
                    (v (σ (dblIdx1 hkg s)) 1 * v (σ (dblIdx1 hkg s)) 0)
                else
                  v (σ (dblIdx0 hkg s)) 0 * v (σ (dblIdx0 hkg s)) 0 *
                    (v (σ (dblIdx1 hkg s)) 1 * v (σ (dblIdx1 hkg s)) 1)) := by ring
        _ = _ := by
          congr 1
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun s _ => ?_
          cases ε s <;> simp
    rw [Finset.sum_congr rfl fun ε _ => hper_eps ε, ← Complex.ofReal_sum]
    congr 1
    rw [← Finset.mul_sum,
      sum_bool_fun_prod (g - k) (fun s b =>
        if b then
          -(v (σ (dblIdx0 hkg s)) 0 * v (σ (dblIdx0 hkg s)) 1 *
            (v (σ (dblIdx1 hkg s)) 1 * v (σ (dblIdx1 hkg s)) 0))
        else
          v (σ (dblIdx0 hkg s)) 0 * v (σ (dblIdx0 hkg s)) 0 *
            (v (σ (dblIdx1 hkg s)) 1 * v (σ (dblIdx1 hkg s)) 1))]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold det2Vec
    ring
  -- Sum `.re` over `|S| = i` and `|T| = j`
  have hsum_asym :
      hermiteTopSymBlock L hkg u
        (torusIterCupProduct (powerLattice L 2) (2 * g - k)
          (fun m => rankOneDivisor L R 2 (v m))) i j =
      ∑ σ : Equiv.Perm (Fin (2 * g - k)),
        asymWt σ *
          polySymCoeff k (fun r => v (σ (sngIdx hkg r))) i *
          polySymCoeff k (fun r => v (σ (sngIdx hkg r))) j := by
    unfold hermiteTopSymBlock
    simp_rw [hpair, ← Complex.ofReal_sum, Complex.ofReal_re]
    conv_lhs =>
      arg 2; ext S
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hST :
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
         ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
          (∏ r : Fin k,
            (if r ∈ S then v (σ (sngIdx hkg r)) 0 else v (σ (sngIdx hkg r)) 1) *
              (if r ∈ T then v (σ (sngIdx hkg r)) 0 else v (σ (sngIdx hkg r)) 1)) *
            asymWt σ) =
        asymWt σ *
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
            ∏ r : Fin k, if r ∈ S then v (σ (sngIdx hkg r)) 0 else v (σ (sngIdx hkg r)) 1) *
          (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
            ∏ r : Fin k, if r ∈ T then v (σ (sngIdx hkg r)) 0 else v (σ (sngIdx hkg r)) 1) := by
      have hprod_sums :
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
            ∏ r : Fin k, if r ∈ S then v (σ (sngIdx hkg r)) 0 else v (σ (sngIdx hkg r)) 1) *
          (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
            ∏ r : Fin k, if r ∈ T then v (σ (sngIdx hkg r)) 0 else v (σ (sngIdx hkg r)) 1) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
           ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
            (∏ r : Fin k, if r ∈ S then v (σ (sngIdx hkg r)) 0 else v (σ (sngIdx hkg r)) 1) *
              (∏ r : Fin k, if r ∈ T then v (σ (sngIdx hkg r)) 0 else v (σ (sngIdx hkg r)) 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ => Finset.mul_sum _ _ _
      rw [mul_assoc, hprod_sums, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.prod_mul_distrib]
      ring
    rw [hST]
    rfl
  rw [hsum_asym]
  -- Coset average over `δ : Fin (g - k) → Bool` (`2^{g - k}` elements)
  have h2pow_ne : ((2 : ℝ) ^ (g - k)) ≠ 0 := by positivity
  suffices hmul :
      ((2 : ℝ) ^ (g - k)) *
        (∑ σ : Equiv.Perm (Fin (2 * g - k)),
          asymWt σ *
            polySymCoeff k (fun r => v (σ (sngIdx hkg r))) i *
            polySymCoeff k (fun r => v (σ (sngIdx hkg r))) j) =
      ∑ σ : Equiv.Perm (Fin (2 * g - k)),
        (∏ s : Fin (g - k),
          (det2Vec (v (σ (dblIdx0 hkg s))) (v (σ (dblIdx1 hkg s)))) ^ 2) *
        polySymCoeff k (fun r => v (σ (sngIdx hkg r))) i *
        polySymCoeff k (fun r => v (σ (sngIdx hkg r))) j by
    rw [← hmul, inv_mul_cancel_left₀ h2pow_ne]
  have hcard_bool : (Fintype.card (Fin (g - k) → Bool) : ℝ) = (2 : ℝ) ^ (g - k) := by
    simp
  have hconst :
      ((2 : ℝ) ^ (g - k)) *
        (∑ σ : Equiv.Perm (Fin (2 * g - k)),
          asymWt σ *
            polySymCoeff k (fun r => v (σ (sngIdx hkg r))) i *
            polySymCoeff k (fun r => v (σ (sngIdx hkg r))) j) =
      ∑ δ : Fin (g - k) → Bool,
        ∑ σ : Equiv.Perm (Fin (2 * g - k)),
          asymWt σ *
            polySymCoeff k (fun r => v (σ (sngIdx hkg r))) i *
            polySymCoeff k (fun r => v (σ (sngIdx hkg r))) j := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_bool]
  rw [hconst]
  have hreidx_delta (δ : Fin (g - k) → Bool) :
      (∑ σ : Equiv.Perm (Fin (2 * g - k)),
        asymWt σ *
          polySymCoeff k (fun r => v (σ (sngIdx hkg r))) i *
          polySymCoeff k (fun r => v (σ (sngIdx hkg r))) j) =
      ∑ σ : Equiv.Perm (Fin (2 * g - k)),
        asymWt (σ * dblFlipPerm hkg δ) *
          polySymCoeff k (fun r => v (σ (sngIdx hkg r))) i *
          polySymCoeff k (fun r => v (σ (sngIdx hkg r))) j := by
    let mulD : Equiv.Perm (Fin (2 * g - k)) ≃ Equiv.Perm (Fin (2 * g - k)) :=
      { toFun := fun σ => σ * dblFlipPerm hkg δ,
        invFun := fun σ => σ * (dblFlipPerm hkg δ)⁻¹,
        left_inv := fun σ => by simp, right_inv := fun σ => by simp }
    rw [← mulD.sum_comp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hmulD : mulD σ = σ * dblFlipPerm hkg δ := rfl
    rw [hmulD]
    have hsng_eq :
        (fun r : Fin k => v ((σ * dblFlipPerm hkg δ) (sngIdx hkg r))) =
          fun r : Fin k => v (σ (sngIdx hkg r)) := by
      funext r
      change v (σ (dblFlipPerm hkg δ (sngIdx hkg r))) = _
      rw [dblFlipPerm_sngIdx]
    rw [hsng_eq]
  rw [Finset.sum_congr rfl fun δ _ => hreidx_delta δ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hfactor :
      (∑ δ : Fin (g - k) → Bool,
        asymWt (σ * dblFlipPerm hkg δ) *
          polySymCoeff k (fun r => v (σ (sngIdx hkg r))) i *
          polySymCoeff k (fun r => v (σ (sngIdx hkg r))) j) =
      (∑ δ : Fin (g - k) → Bool, asymWt (σ * dblFlipPerm hkg δ)) *
        polySymCoeff k (fun r => v (σ (sngIdx hkg r))) i *
        polySymCoeff k (fun r => v (σ (sngIdx hkg r))) j := by
    simp_rw [mul_assoc, ← Finset.sum_mul]
  rw [hfactor]
  refine congrArg (fun X => X * _ * _) ?_
  have hasym_delta (δ : Fin (g - k) → Bool) :
      asymWt (σ * dblFlipPerm hkg δ) =
        ∏ s : Fin (g - k),
          if δ s then
            v (σ (dblIdx1 hkg s)) 0 * v (σ (dblIdx0 hkg s)) 1 *
              det2Vec (v (σ (dblIdx1 hkg s))) (v (σ (dblIdx0 hkg s)))
          else
            v (σ (dblIdx0 hkg s)) 0 * v (σ (dblIdx1 hkg s)) 1 *
              det2Vec (v (σ (dblIdx0 hkg s))) (v (σ (dblIdx1 hkg s))) := by
    dsimp [asymWt]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [dblFlipPerm_dblIdx0, dblFlipPerm_dblIdx1]
    cases δ s <;> simp
  simp_rw [hasym_delta]
  rw [sum_bool_fun_prod (g - k) (fun s b =>
      if b then
        v (σ (dblIdx1 hkg s)) 0 * v (σ (dblIdx0 hkg s)) 1 *
          det2Vec (v (σ (dblIdx1 hkg s))) (v (σ (dblIdx0 hkg s)))
      else
        v (σ (dblIdx0 hkg s)) 0 * v (σ (dblIdx1 hkg s)) 1 *
          det2Vec (v (σ (dblIdx0 hkg s))) (v (σ (dblIdx1 hkg s))))]
  refine Finset.prod_congr rfl fun s _ => ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold det2Vec
  ring

/-! ### 3. Unified extremal-ray criterion and the positive cases `k = 1` and `k = 2` -/

/-- If every nonzero `polySymCoeff k v` ray is realizable in
`SymPsef1CanonicalCone L R 2 (2 * g - k)` and every semipositive rank-`1` block vector factors as
`polySymCoeff k v`, then the full second-half Question 4.7 extremal-ray equivalence holds in
codimension `2 * g - k`. -/
theorem question4_7_secondHalf_of_realizable
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hk : 1 ≤ k) (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (hrealize : ∀ v : Fin k → Fin 2 → ℝ, polySymCoeff k v ≠ 0 →
      ∃ Q ∈ SymPsef1CanonicalCone L R 2 (2 * g - k), ∃ C : ℝ, 0 < C ∧
        ∀ i j : Fin (k + 1),
          hermiteTopSymBlock L hkg u Q i j =
            C * polySymCoeff k v i * polySymCoeff k v j)
    (hfactor : ∀ α ∈ SemiCanonicalCone L R 2 (2 * g - k),
      ∀ lam : ℝ, 0 < lam → ∀ w : Fin (k + 1) → ℝ, w ≠ 0 →
        (∀ i j : Fin (k + 1), hermiteTopSymBlock L hkg u α i j = lam * w i * w j) →
        ∃ v : Fin k → Fin 2 → ℝ, ∀ i : Fin (k + 1), w i = polySymCoeff k v i)
    {α : TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - k))}
    (hα_can : α ∈ CanonicalCycleSpace L R 2 (2 * g - k)) :
    IsExtremalConeElement (SymPsef1CanonicalCone L R 2 (2 * g - k)) α ↔
      (α ∈ SemiCanonicalCone L R 2 (2 * g - k) ∧
        Matrix.rank (hermiteTopSymBlock L hkg u α) = 1) := by
  have hg : 1 ≤ g := Nat.le_trans hk hkg
  let m := 2 * g - k
  have hsym_sub_semi : SymPsef1CanonicalCone L R 2 m ⊆ SemiCanonicalCone L R 2 m :=
    Set.Subset.trans (symPsef1Canonical_subset_strongCanonical L R 2 m)
      (strongCanonical_subset_semiCanonical L R 2 m)
  have hsmul_cone :
      ∀ {c : ℝ} {Q : TorusDeRhamCohomology (powerLattice L 2) (2 * m)},
        0 ≤ c → Q ∈ SymPsef1CanonicalCone L R 2 m →
          (c : ℂ) • Q ∈ SymPsef1CanonicalCone L R 2 m := by
    intro c Q hc hQ
    rw [symPsef1Canonical_two_eq_rankOneProductCone L R hg hB m] at hQ ⊢
    exact rankOneProductCone_real_smul L R 2 m hc hQ
  have hsum_cone :
      ∀ {ι : Type} (s : Finset ι)
        (f : ι → TorusDeRhamCohomology (powerLattice L 2) (2 * m)),
        (∀ r ∈ s, f r ∈ SymPsef1CanonicalCone L R 2 m) →
          (∑ r ∈ s, f r) ∈ SymPsef1CanonicalCone L R 2 m := by
    intro ι s f hf
    rw [symPsef1Canonical_two_eq_rankOneProductCone L R hg hB m]
    refine rankOneProductCone_sum L R 2 m s f fun r hr => ?_
    rw [← symPsef1Canonical_two_eq_rankOneProductCone L R hg hB m]
    exact hf r hr
  refine ⟨fun ⟨hα_sym, hα_ne, hextr⟩ => ?_, fun ⟨hα_semi, hrank⟩ => ?_⟩
  · refine ⟨hsym_sub_semi hα_sym, ?_⟩
    have hα_prod : α ∈ RankOneProductCone L R 2 m := by
      rw [← symPsef1Canonical_two_eq_rankOneProductCone L R hg hB m]
      exact hα_sym
    obtain ⟨N, c, v, hc, hsum⟩ := hα_prod
    let P (r : Fin N) : TorusDeRhamCohomology (powerLattice L 2) (2 * m) :=
      torusIterCupProduct (powerLattice L 2) m (fun j => rankOneDivisor L R 2 (v r j))
    have hP_mem (r : Fin N) : P r ∈ SymPsef1CanonicalCone L R 2 m := by
      rw [symPsef1Canonical_two_eq_rankOneProductCone L R hg hB m]
      refine ⟨1, fun _ => 1, fun _ => v r, fun _ => zero_le_one, ?_⟩
      simp [P]
    have hex_r : ∃ r₀ : Fin N, ((c r₀ : ℂ) • P r₀) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hα_ne (hsum.trans (Finset.sum_eq_zero fun r _ => hall r))
    obtain ⟨r₀, hr₀_ne⟩ := hex_r
    let β₀ := (c r₀ : ℂ) • P r₀
    let γ₀ := ∑ r ∈ Finset.univ.erase r₀, (c r : ℂ) • P r
    have hβ₀_mem : β₀ ∈ SymPsef1CanonicalCone L R 2 m := hsmul_cone (hc r₀) (hP_mem r₀)
    have hγ₀_mem : γ₀ ∈ SymPsef1CanonicalCone L R 2 m :=
      hsum_cone (Finset.univ.erase r₀) (fun r => (c r : ℂ) • P r) fun r _ =>
        hsmul_cone (hc r) (hP_mem r)
    have hdecomp₀ : α = β₀ + γ₀ := by
      rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
    obtain ⟨t₀, ht₀_nonneg, hβ₀_eq⟩ := hextr β₀ hβ₀_mem γ₀ hγ₀_mem hdecomp₀
    have ht₀_ne : t₀ ≠ 0 := by
      intro h0; rw [h0] at hβ₀_eq; simp at hβ₀_eq; exact hr₀_ne hβ₀_eq
    have hc₀_ne : c r₀ ≠ 0 := fun h0 => hr₀_ne (by simp [h0])
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_nonneg (Ne.symm ht₀_ne)
    have hc₀_pos : 0 < c r₀ := lt_of_le_of_ne (hc r₀) (Ne.symm hc₀_ne)
    let μ₀ : ℝ := c r₀ / t₀
    have hμ₀_pos : 0 < μ₀ := div_pos hc₀_pos ht₀_pos
    have hα_single : α = (μ₀ : ℂ) • P r₀ := by
      have htC : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀_ne
      calc
        α = ((t₀ : ℂ)⁻¹ * (t₀ : ℂ)) • α := by rw [inv_mul_cancel₀ htC, one_smul]
        _ = (t₀ : ℂ)⁻¹ • ((t₀ : ℂ) • α) := mul_smul _ _ _
        _ = (t₀ : ℂ)⁻¹ • ((c r₀ : ℂ) • P r₀) := by rw [← hβ₀_eq]
        _ = (μ₀ : ℂ) • P r₀ := by
            rw [smul_smul]; congr 1; change (t₀ : ℂ)⁻¹ * (c r₀ : ℂ) = ((c r₀ / t₀ : ℝ) : ℂ); push_cast; ring
    -- Decompose `P r₀` into active `σ ∈ Perm (Fin m)` rays and realize each in `SymPsef1CanonicalCone`
    let v₀ : Fin (2 * g - k) → Fin 2 → ℝ := v r₀
    let W (σ : Equiv.Perm (Fin (2 * g - k))) : ℝ :=
      ((2 : ℝ) ^ (g - k))⁻¹ *
        ∏ s : Fin (g - k),
          (det2Vec (v₀ (σ (dblIdx0 hkg s))) (v₀ (σ (dblIdx1 hkg s)))) ^ 2
    let vSub (σ : Equiv.Perm (Fin (2 * g - k))) : Fin k → Fin 2 → ℝ :=
      fun r => v₀ (σ (sngIdx hkg r))
    have hW_nonneg (σ : Equiv.Perm (Fin (2 * g - k))) : 0 ≤ W σ :=
      mul_nonneg (inv_nonneg.mpr (by positivity))
        (Finset.prod_nonneg fun _ _ => sq_nonneg _)
    let Act : Finset (Equiv.Perm (Fin (2 * g - k))) :=
      Finset.univ.filter fun σ => W σ ≠ 0 ∧ polySymCoeff k (vSub σ) ≠ 0
    have hB_act (i j : Fin (k + 1)) :
        hermiteTopSymBlock L hkg u α i j =
          ∑ σ ∈ Act, (μ₀ * W σ) * polySymCoeff k (vSub σ) i * polySymCoeff k (vSub σ) j := by
      rw [hα_single, hermiteTopSymBlock_real_smul, Matrix.smul_apply, smul_eq_mul,
        hermiteTopSymBlock_iterCup_rankOneDivisor L R hkg hB u hu v₀ i j]
      dsimp only [W, vSub]
      rw [← mul_assoc, Finset.mul_sum]
      trans (∑ σ : Equiv.Perm (Fin (2 * g - k)),
        (μ₀ * (((2 : ℝ) ^ (g - k))⁻¹ *
          ∏ s : Fin (g - k),
            (det2Vec (v₀ (σ (dblIdx0 hkg s))) (v₀ (σ (dblIdx1 hkg s)))) ^ 2)) *
          polySymCoeff k (fun r => v₀ (σ (sngIdx hkg r))) i *
          polySymCoeff k (fun r => v₀ (σ (sngIdx hkg r))) j)
      · refine Finset.sum_congr rfl fun σ _ => by ring
      · symm
        refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
        simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
          not_not] at hnot
        rcases hnot with hW0 | hw0
        · dsimp only [W] at hW0; rw [hW0]; ring
        · have hwi : polySymCoeff k (fun r => v₀ (σ (sngIdx hkg r))) i = 0 := congrFun hw0 i
          rw [hwi]; ring
    have hB_ne : hermiteTopSymBlock L hkg u α ≠ 0 :=
      fun h0 => hα_ne ((hermiteTopSymBlock_eq_zero_iff_on_canonical L R hkg hB u hu hα_can).mp h0)
    have hAct_nonempty : Act.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hB_ne
      ext i j
      rw [hB_act i j, hempty, Finset.sum_empty, Matrix.zero_apply]
    obtain ⟨σ₀, hσ₀⟩ := hAct_nonempty
    let Q_of (σ : {σ // σ ∈ Act}) :
        TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - k)) :=
      Classical.choose (hrealize (vSub σ.1) (Finset.mem_filter.mp σ.2).2.2)
    have hQ_mem (σ : {σ // σ ∈ Act}) :
        Q_of σ ∈ SymPsef1CanonicalCone L R 2 (2 * g - k) :=
      (Classical.choose_spec (hrealize (vSub σ.1) (Finset.mem_filter.mp σ.2).2.2)).1
    let C_of (σ : {σ // σ ∈ Act}) : ℝ :=
      Classical.choose
        (Classical.choose_spec (hrealize (vSub σ.1) (Finset.mem_filter.mp σ.2).2.2)).2
    have hC_pos (σ : {σ // σ ∈ Act}) : 0 < C_of σ :=
      (Classical.choose_spec
        (Classical.choose_spec (hrealize (vSub σ.1) (Finset.mem_filter.mp σ.2).2.2)).2).1
    have hQ_block (σ : {σ // σ ∈ Act}) (i j : Fin (k + 1)) :
        hermiteTopSymBlock L hkg u (Q_of σ) i j =
          C_of σ * polySymCoeff k (vSub σ.1) i * polySymCoeff k (vSub σ.1) j :=
      (Classical.choose_spec
        (Classical.choose_spec (hrealize (vSub σ.1) (Finset.mem_filter.mp σ.2).2.2)).2).2 i j
    let R_of (σ : {σ // σ ∈ Act}) :
        TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - k)) :=
      ((μ₀ * W σ.1 / C_of σ : ℝ) : ℂ) • Q_of σ
    have hR_mem (σ : {σ // σ ∈ Act}) :
        R_of σ ∈ SymPsef1CanonicalCone L R 2 (2 * g - k) :=
      hsmul_cone (div_nonneg (mul_nonneg (le_of_lt hμ₀_pos) (hW_nonneg σ.1))
        (le_of_lt (hC_pos σ))) (hQ_mem σ)
    have hsum_R_mem : (∑ σ : {σ // σ ∈ Act}, R_of σ) ∈ SymPsef1CanonicalCone L R 2 (2 * g - k) :=
      hsum_cone Finset.univ R_of fun σ _ => hR_mem σ
    have hα_eq_sum_R : α = ∑ σ : {σ // σ ∈ Act}, R_of σ := by
      refine hermiteTopSymBlock_injective_on_canonical L R hkg hB u hu hα_can
        (hsym_sub_semi hsum_R_mem).2 ?_
      ext i j
      rw [hB_act i j, hermiteTopSymBlock_sum, Matrix.sum_apply, ← Finset.sum_attach Act]
      refine Finset.sum_congr rfl fun σ _ => ?_
      dsimp only [R_of]
      rw [hermiteTopSymBlock_real_smul, Matrix.smul_apply, smul_eq_mul, hQ_block σ i j]
      have hC_ne : C_of σ ≠ 0 := ne_of_gt (hC_pos σ)
      field_simp [hC_ne]
    let s₀ : {σ // σ ∈ Act} := ⟨σ₀, hσ₀⟩
    let β₁ := R_of s₀
    let γ₁ := ∑ s ∈ Finset.univ.erase s₀, R_of s
    have hβ₁_mem : β₁ ∈ SymPsef1CanonicalCone L R 2 (2 * g - k) := hR_mem s₀
    have hγ₁_mem : γ₁ ∈ SymPsef1CanonicalCone L R 2 (2 * g - k) :=
      hsum_cone (Finset.univ.erase s₀) R_of fun s _ => hR_mem s
    have hdecomp₁ : α = β₁ + γ₁ := by
      rw [hα_eq_sum_R, ← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
    obtain ⟨t₁, _ht₁_nonneg, hβ₁_eq⟩ := hextr β₁ hβ₁_mem γ₁ hγ₁_mem hdecomp₁
    obtain ⟨hW₀_ne, hw₀_ne⟩ := (Finset.mem_filter.mp hσ₀).2
    have hB_β₁ (i j : Fin (k + 1)) :
        hermiteTopSymBlock L hkg u β₁ i j =
          (μ₀ * W σ₀) * polySymCoeff k (vSub σ₀) i * polySymCoeff k (vSub σ₀) j := by
      dsimp only [β₁, R_of, s₀]
      rw [hermiteTopSymBlock_real_smul, Matrix.smul_apply, smul_eq_mul, hQ_block ⟨σ₀, hσ₀⟩ i j]
      have hC_ne : C_of ⟨σ₀, hσ₀⟩ ≠ 0 := ne_of_gt (hC_pos ⟨σ₀, hσ₀⟩)
      field_simp [hC_ne]
    have hβ₁_ne : β₁ ≠ 0 := by
      intro h0
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (k + 1), polySymCoeff k (vSub σ₀) i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hw₀_ne (funext hall)
      have hentry := hB_β₁ i₀ i₀
      rw [h0, hermiteTopSymBlock_zero, Matrix.zero_apply] at hentry
      have hne_prod : (μ₀ * W σ₀) * polySymCoeff k (vSub σ₀) i₀ *
          polySymCoeff k (vSub σ₀) i₀ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt hμ₀_pos) hW₀_ne) hi₀) hi₀
      exact hne_prod hentry.symm
    have ht₁_ne : t₁ ≠ 0 := by
      intro h0; rw [h0] at hβ₁_eq; simp at hβ₁_eq; exact hβ₁_ne hβ₁_eq
    have hB_α :
        hermiteTopSymBlock L hkg u α =
          Matrix.of fun i j : Fin (k + 1) =>
            ((μ₀ * W σ₀) / t₁) *
              polySymCoeff k (vSub σ₀) i * polySymCoeff k (vSub σ₀) j := by
      ext i j
      have h1 := congrFun (congrFun (congrArg (hermiteTopSymBlock L hkg u) hβ₁_eq) i) j
      rw [hB_β₁ i j, hermiteTopSymBlock_real_smul, Matrix.smul_apply, smul_eq_mul] at h1
      simp only [Matrix.of_apply]
      have : hermiteTopSymBlock L hkg u α i j =
          ((t₁ * hermiteTopSymBlock L hkg u α i j) / t₁) := by
        field_simp [ht₁_ne]
      rw [this, ← h1]
      ring
    have hsc_ne : (μ₀ * W σ₀) / t₁ ≠ 0 :=
      div_ne_zero (mul_ne_zero (ne_of_gt hμ₀_pos) hW₀_ne) ht₁_ne
    rw [hB_α]
    exact matrix_rank_outerProduct_eq_one hsc_ne hw₀_ne
  · obtain ⟨lam, w, hlam_pos, hw_ne, hB0⟩ :=
      symm_psd_rank_one_eq_outerProduct
        (hermiteTopSymBlock_symm_on_canonical L R hkg hB u hu hα_can)
        (hermiteTopSymBlock_psd_of_semiPositive L hkg u hα_semi.1) hrank
    obtain ⟨v, hv⟩ := hfactor α hα_semi lam hlam_pos w hw_ne hB0
    have hpoly_ne : polySymCoeff k v ≠ 0 := by
      intro h0
      exact hw_ne (funext fun i => (hv i).trans (congrFun h0 i))
    obtain ⟨Q, hQ_mem, C, hC_pos, hQ_block⟩ := hrealize v hpoly_ne
    let c₀ : ℝ := lam / C
    have hc₀_pos : 0 < c₀ := div_pos hlam_pos hC_pos
    have hα_eq : α = (c₀ : ℂ) • Q := by
      refine hermiteTopSymBlock_injective_on_canonical L R hkg hB u hu hα_can
        (canonicalCycleSpace_real_smul L R 2 (2 * g - k) c₀ (hsym_sub_semi hQ_mem).2) ?_
      ext i j
      rw [hB0 i j, hv i, hv j, hermiteTopSymBlock_real_smul, Matrix.smul_apply, smul_eq_mul,
        hQ_block i j]
      dsimp only [c₀]
      have hC_ne : C ≠ 0 := ne_of_gt hC_pos
      field_simp [hC_ne]
    have hα_sym : α ∈ SymPsef1CanonicalCone L R 2 (2 * g - k) := by
      rw [hα_eq]
      exact hsmul_cone (le_of_lt hc₀_pos) hQ_mem
    have hα_ne : α ≠ 0 := by
      intro h0
      rw [h0, hermiteTopSymBlock_zero, Matrix.rank_zero] at hrank
      omega
    refine ⟨hα_sym, hα_ne, fun β hβ γ hγ hsum => ?_⟩
    have hβ_semi : β ∈ SemiCanonicalCone L R 2 (2 * g - k) := hsym_sub_semi hβ
    have hγ_semi : γ ∈ SemiCanonicalCone L R 2 (2 * g - k) := hsym_sub_semi hγ
    have hB_sum :
        hermiteTopSymBlock L hkg u α =
          hermiteTopSymBlock L hkg u β + hermiteTopSymBlock L hkg u γ := by
      rw [hsum, hermiteTopSymBlock_add]
    obtain ⟨c, hc_nonneg, hBβ_smul⟩ :=
      symm_psd_le_rankOne_eq_smul hlam_pos hw_ne hB0
        (hermiteTopSymBlock_symm_on_canonical L R hkg hB u hu hβ_semi.2)
        (hermiteTopSymBlock_psd_of_semiPositive L hkg u hβ_semi.1)
        (hermiteTopSymBlock_psd_of_semiPositive L hkg u hγ_semi.1)
        hB_sum
    refine ⟨c, hc_nonneg, ?_⟩
    refine hermiteTopSymBlock_injective_on_canonical L R hkg hB u hu hβ_semi.2
      (canonicalCycleSpace_real_smul L R 2 (2 * g - k) c hα_can) ?_
    rw [hermiteTopSymBlock_real_smul, hBβ_smul]

/-! #### Positive case `k = 1` (`1 ≤ g`, codimension `2g - 1`) -/

private theorem polySymCoeff_one_val (v : Fin 1 → Fin 2 → ℝ) :
    polySymCoeff 1 v 0 = v 0 1 ∧ polySymCoeff 1 v 1 = v 0 0 := by
  refine ⟨?_, ?_⟩
  · unfold polySymCoeff
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro S hS hne
      have hc : S.card = 0 := (Finset.mem_filter.mp hS).2
      exact False.elim (hne (Finset.card_eq_zero.mp hc))
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, rfl⟩))
  · unfold polySymCoeff
    rw [Finset.sum_eq_single Finset.univ]
    · simp
    · intro S hS hne
      have hc : S.card = 1 := (Finset.mem_filter.mp hS).2
      exact False.elim (hne (Finset.eq_univ_of_card S (by simpa using hc)))
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩))

/-- Positive case `k = 1` (`codimension 2g - 1`, `1 ≤ g`) of the second half of Question 4.7. -/
theorem question4_7_secondHalf_at_one
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hg : 1 ≤ g) (h1g : 1 ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {α : TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - 1))}
    (hα_can : α ∈ CanonicalCycleSpace L R 2 (2 * g - 1)) :
    IsExtremalConeElement (SymPsef1CanonicalCone L R 2 (2 * g - 1)) α ↔
      (α ∈ SemiCanonicalCone L R 2 (2 * g - 1) ∧
        Matrix.rank (hermiteTopSymBlock L h1g u α) = 1) := by
  refine question4_7_secondHalf_of_realizable L R (le_refl 1) h1g hB u hu
    (fun v₀ hv₀_ne => ?_) (fun _ _ _ _ w _ _ => ?_) hα_can
  · let a : Fin 2 → ℝ := v₀ 0
    let aPerp : Fin 2 → ℝ := ![-a 1, a 0]
    have ha_sq_pos : 0 < a 0 ^ 2 + a 1 ^ 2 := by
      obtain ⟨hp0, hp1⟩ := polySymCoeff_one_val v₀
      by_contra hle
      have h0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
      have h1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
      apply hv₀_ne
      funext i; fin_cases i
      · exact hp0.trans h1
      · exact hp1.trans h0
    let V_vec : Fin (2 * g - 1) → Fin 2 → ℝ :=
      fun m => if m.1 < g then a else aPerp
    let Q := torusIterCupProduct (powerLattice L 2) (2 * g - 1)
      (fun m => rankOneDivisor L R 2 (V_vec m))
    have hQ_mem : Q ∈ SymPsef1CanonicalCone L R 2 (2 * g - 1) := by
      rw [symPsef1Canonical_two_eq_rankOneProductCone L R hg hB (2 * g - 1)]
      refine ⟨1, fun _ => 1, fun _ => V_vec, fun _ => zero_le_one, ?_⟩
      simp [Q]
    let d_wt (σ : Equiv.Perm (Fin (2 * g - 1))) : ℝ :=
      ∏ s : Fin (g - 1),
        (det2Vec (V_vec (σ (dblIdx0 h1g s))) (V_vec (σ (dblIdx1 h1g s)))) ^ 2
    -- Every `σ` with `d_wt σ ≠ 0` forces `(σ (sngIdx h1g 0)).1 < g`!
    have hsng_lt_of_ne (σ : Equiv.Perm (Fin (2 * g - 1))) (hd : d_wt σ ≠ 0) :
        (σ (sngIdx h1g 0)).1 < g := by
      by_contra hge0
      have hpick (s : Fin (g - 1)) :
          ∃ idx_s : Fin (2 * g - 1),
            (idx_s = dblIdx0 h1g s ∨ idx_s = dblIdx1 h1g s) ∧ g ≤ (σ idx_s).1 := by
        have hfac_ne :
            (det2Vec (V_vec (σ (dblIdx0 h1g s))) (V_vec (σ (dblIdx1 h1g s)))) ^ 2 ≠ 0 :=
          fun h0 => hd (Finset.prod_eq_zero (Finset.mem_univ s) h0)
        by_cases h0 : g ≤ (σ (dblIdx0 h1g s)).1
        · exact ⟨dblIdx0 h1g s, Or.inl rfl, h0⟩
        · by_cases h1 : g ≤ (σ (dblIdx1 h1g s)).1
          · exact ⟨dblIdx1 h1g s, Or.inr rfl, h1⟩
          · exfalso; apply hfac_ne
            have hlt0 : (σ (dblIdx0 h1g s)).1 < g := by omega
            have hlt1 : (σ (dblIdx1 h1g s)).1 < g := by omega
            simp [V_vec, hlt0, hlt1, det2Vec_self]
      let f : Option (Fin (g - 1)) → Fin (2 * g - 1)
        | none => σ (sngIdx h1g 0)
        | some s => σ (Classical.choose (hpick s))
      have hf_ge (o : Option (Fin (g - 1))) : g ≤ (f o).1 := by
        cases o with
        | none => dsimp [f]; omega
        | some s => exact (Classical.choose_spec (hpick s)).2
      have hf_inj : Function.Injective f := by
        intro o₁ o₂ hEq
        cases o₁ with
        | none =>
            cases o₂ with
            | none => rfl
            | some s₂ =>
                have hidx := σ.injective hEq
                rcases (Classical.choose_spec (hpick s₂)).1 with h | h <;>
                  (rw [h] at hidx; have hv := congrArg Fin.val hidx;
                   dsimp [sngIdx, dblIdx0, dblIdx1] at hv; omega)
        | some s₁ =>
            cases o₂ with
            | none =>
                have hidx := σ.injective hEq
                rcases (Classical.choose_spec (hpick s₁)).1 with h | h <;>
                  (rw [h] at hidx; have hv := congrArg Fin.val hidx;
                   dsimp [sngIdx, dblIdx0, dblIdx1] at hv; omega)
            | some s₂ =>
                have hidx := σ.injective hEq
                congr 1; apply Fin.ext
                rcases (Classical.choose_spec (hpick s₁)).1 with h1 | h1 <;>
                  rcases (Classical.choose_spec (hpick s₂)).1 with h2 | h2 <;>
                  (rw [h1, h2] at hidx; have hv := congrArg Fin.val hidx;
                   dsimp [dblIdx0, dblIdx1] at hv; omega)
      let highSet : Finset (Fin (2 * g - 1)) :=
        Finset.univ.filter fun m : Fin (2 * g - 1) => g ≤ m.1
      have hsub : Finset.univ.image f ⊆ highSet := fun m hm => by
        obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_ge o⟩
      have hhigh_card : highSet.card = g - 1 := by
        let embH : Fin (g - 1) → Fin (2 * g - 1) := fun s => ⟨g + s.1, by omega⟩
        have hinjH : Function.Injective embH :=
          fun s₁ s₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp [embH] at this; omega)
        have himgH : highSet = Finset.univ.image embH := by
          ext m; simp only [highSet, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image, embH]
          exact ⟨fun h => ⟨⟨m.1 - g, by omega⟩, Fin.ext (by dsimp; omega)⟩,
            fun ⟨s, hs⟩ => by rw [← hs]; dsimp; omega⟩
        rw [himgH, Finset.card_image_of_injective Finset.univ hinjH,
          Finset.card_univ, Fintype.card_fin]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective Finset.univ hf_inj, hhigh_card,
        Finset.card_univ, Fintype.card_option, Fintype.card_fin] at hle
      omega
    -- Construct witness `σ₀ : Perm (Fin (2 * g - 1))` with `d_wt σ₀ > 0`
    let gF (idx : Fin (2 * g - 1)) : Fin (2 * g - 1) :=
      if h0 : idx.1 = 0 then ⟨0, by omega⟩
      else if (idx.1 - 1) % 2 = 0 then ⟨1 + (idx.1 - 1) / 2, by have := idx.2; omega⟩
      else ⟨g + (idx.1 - 1) / 2, by have := idx.2; omega⟩
    have hgF_inj : Function.Injective gF := by
      intro x y hEq
      have hx := x.2; have hy := y.2
      have hv := congrArg Fin.val hEq
      dsimp [gF] at hv
      split_ifs at hv <;> (dsimp only at hv; exact Fin.ext (by omega))
    let σ₀ : Equiv.Perm (Fin (2 * g - 1)) :=
      Equiv.ofBijective gF ((Fintype.bijective_iff_injective_and_card gF).mpr ⟨hgF_inj, rfl⟩)
    have hd_σ₀_pos : 0 < d_wt σ₀ := by
      refine Finset.prod_pos fun s _ => ?_
      have h0 : σ₀ (dblIdx0 h1g s) = ⟨1 + s.1, by omega⟩ := by
        change gF (dblIdx0 h1g s) = _
        dsimp [gF, dblIdx0]
        split_ifs <;> first | (exfalso; omega) | (exact Fin.ext (by dsimp; omega))
      have h1 : σ₀ (dblIdx1 h1g s) = ⟨g + s.1, by omega⟩ := by
        change gF (dblIdx1 h1g s) = _
        dsimp [gF, dblIdx1]
        split_ifs <;> first | (exfalso; omega) | (exact Fin.ext (by dsimp; omega))
      rw [h0, h1]
      have hlt0 : (⟨1 + s.1, by omega⟩ : Fin (2 * g - 1)).1 < g := by dsimp; omega
      have hge1 : ¬((⟨g + s.1, by omega⟩ : Fin (2 * g - 1)).1 < g) := by dsimp; omega
      simp only [V_vec, hlt0, hge1, ↓reduceIte]
      have hdet : det2Vec a aPerp = a 0 ^ 2 + a 1 ^ 2 := by
        dsimp [det2Vec, aPerp]; ring
      rw [hdet]
      exact sq_pos_of_pos ha_sq_pos
    let C : ℝ := ((2 : ℝ) ^ (g - 1))⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * g - 1)), d_wt σ
    have hC_pos : 0 < C := by
      refine mul_pos (inv_pos.mpr (by positivity)) ?_
      have hle : d_wt σ₀ ≤ ∑ σ : Equiv.Perm (Fin (2 * g - 1)), d_wt σ :=
        Finset.single_le_sum (fun σ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ σ₀)
      linarith
    refine ⟨Q, hQ_mem, C, hC_pos, fun i j => ?_⟩
    rw [hermiteTopSymBlock_iterCup_rankOneDivisor L R h1g hB u hu V_vec i j]
    dsimp only [C]
    rw [mul_assoc, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hd : d_wt σ = 0
    · dsimp only [d_wt] at hd ⊢; rw [hd]; ring
    · have hlt := hsng_lt_of_ne σ hd
      have hv_eq : (fun r : Fin 1 => V_vec (σ (sngIdx h1g r))) = v₀ := by
        funext r; fin_cases r
        change V_vec (σ (sngIdx h1g 0)) = v₀ 0
        dsimp [V_vec]; rw [ite_eq_left hlt]
      rw [hv_eq]
      dsimp only [d_wt]; ring
  · refine ⟨fun _ p => if p = 0 then w 1 else w 0, fun i => ?_⟩
    obtain ⟨hp0, hp1⟩ := polySymCoeff_one_val (fun _ p => if p = 0 then w 1 else w 0)
    fin_cases i
    · simpa using hp0.symm
    · simpa using hp1.symm

/-! #### Positive case `k = 2` (`2 ≤ g`, codimension `2g - 2`) -/

private theorem fin3_eq_or (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨v, hv⟩
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem polySymCoeff_two_val (v : Fin 2 → Fin 2 → ℝ) :
    polySymCoeff 2 v 0 = v 0 1 * v 1 1 ∧
    polySymCoeff 2 v 1 = v 0 0 * v 1 1 + v 0 1 * v 1 0 ∧
    polySymCoeff 2 v 2 = v 0 0 * v 1 0 := by
  have hsets1 :
      Finset.univ.filter (fun S : Finset (Fin 2) => S.card = 1) =
        ({({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} : Finset (Finset (Fin 2))) := by
    decide
  refine ⟨?_, ?_, ?_⟩
  · unfold polySymCoeff
    rw [Finset.sum_eq_single ∅]
    · simp [Fin.prod_univ_two]
    · intro S hS hne
      have hc : S.card = 0 := (Finset.mem_filter.mp hS).2
      exact False.elim (hne (Finset.card_eq_zero.mp hc))
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, rfl⟩))
  · unfold polySymCoeff
    change (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 2) => S.card = 1), _) = _
    rw [hsets1, Finset.sum_pair (by decide)]
    simp [Fin.prod_univ_two]
  · unfold polySymCoeff
    rw [Finset.sum_eq_single Finset.univ]
    · simp [Fin.prod_univ_two]
    · intro S hS hne
      have hc : S.card = 2 := (Finset.mem_filter.mp hS).2
      exact False.elim (hne (Finset.eq_univ_of_card S (by simpa using hc)))
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩))

/-- Direct `c = ![1, -1]` semipositivity discriminant on `SemiCanonicalCone L R 2 (2 * g - 2)`:
for every `2 ≤ g` and `α ∈ SemiCanonicalCone L R 2 (2 * g - 2)`,
`0 ≤ B_{1,1}(α) - 4 B_{0,2}(α)`. -/
theorem hermiteTopSymBlock_two_discriminant_nonneg
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (h2g : 2 ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {α : TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - 2))}
    (hα : α ∈ SemiCanonicalCone L R 2 (2 * g - 2)) :
    0 ≤ hermiteTopSymBlock L h2g u α 1 1 -
          4 * hermiteTopSymBlock L h2g u α 0 2 := by
  let c : Fin 2 → ℂ := ![1, -1]
  let x : Fin 2 → Fin (2 * g - 2) → (Fin 2 → V) :=
    ![topSymTupleForSubset h2g u {0}, topSymTupleForSubset h2g u {1}]
  have hpos := hα.1.2 2 c x
  obtain ⟨μ, hμ⟩ := canonicalCycle_eq_sum_canMonomial L R hB (2 * g - 2) hα.2
  rw [hμ] at hpos ⊢
  let F (a b : ℕ) : ℝ :=
    ∑ p ∈ canMonIndexSet (2 * g - 2),
      μ p * fMon (2 * g - 2) p.1.1 p.2.1 (g - 2) a b
  have hpair_val (S T : Finset (Fin 2)) :
      (iterPairContraction (2 * g - 2)
        (topSymTupleForSubset h2g u S) (topSymTupleForSubset h2g u T)
        ((torusDeRhamEquiv (powerLattice L 2) (2 * (2 * g - 2))).symm
          (∑ p ∈ canMonIndexSet (2 * g - 2),
            (μ p : ℂ) • canMonomial L R (2 * g - 2) p.1.1 p.2.1))) =
      (F (S ∩ T).card (2 - (S ∪ T).card) : ℂ) := by
    rw [map_sum, iterPairContraction_sum]
    trans (∑ p ∈ canMonIndexSet (2 * g - 2),
      ((μ p * fMon (2 * g - 2) p.1.1 p.2.1 (g - 2) (S ∩ T).card (2 - (S ∪ T).card) : ℝ) : ℂ))
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hab : p.1.1 + p.2.1 ≤ 2 * g - 2 := (Finset.mem_filter.mp hp).2
      rw [LinearEquiv.map_smul, iterPairContraction_csmul,
        iterPairContraction_topSym_canMonomial L R h2g hB u hu hab S T,
        Complex.ofReal_mul]
    · dsimp [F]; rw [Complex.ofReal_sum]
  have htest_eq :
      (∑ r₁ : Fin 2, ∑ r₂ : Fin 2,
        starRingEnd ℂ (c r₁) * c r₂ *
          iterPairContraction (2 * g - 2) (x r₁) (x r₂)
            ((torusDeRhamEquiv (powerLattice L 2) (2 * (2 * g - 2))).symm
              (∑ p ∈ canMonIndexSet (2 * g - 2),
                (μ p : ℂ) • canMonomial L R (2 * g - 2) p.1.1 p.2.1))).re =
      2 * F 1 1 - 2 * F 0 0 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [c, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hpair_val {0} {0}, hpair_val {0} {1}, hpair_val {1} {0}, hpair_val {1} {1}]
    have hc00 : (({0} ∩ {0} : Finset (Fin 2)).card) = 1 ∧
        2 - (({0} ∪ {0} : Finset (Fin 2)).card) = 1 := by decide
    have hc01 : (({0} ∩ {1} : Finset (Fin 2)).card) = 0 ∧
        2 - (({0} ∪ {1} : Finset (Fin 2)).card) = 0 := by decide
    have hc10 : (({1} ∩ {0} : Finset (Fin 2)).card) = 0 ∧
        2 - (({1} ∪ {0} : Finset (Fin 2)).card) = 0 := by decide
    have hc11 : (({1} ∩ {1} : Finset (Fin 2)).card) = 1 ∧
        2 - (({1} ∪ {1} : Finset (Fin 2)).card) = 1 := by decide
    rw [hc00.1, hc00.2, hc01.1, hc01.2, hc10.1, hc10.2, hc11.1, hc11.2]
    simp only [map_one, map_neg, mul_one, mul_neg, one_mul, neg_mul, neg_neg]
    norm_cast
    ring
  have hB11_eq :
      hermiteTopSymBlock L h2g u
        (∑ p ∈ canMonIndexSet (2 * g - 2),
          (μ p : ℂ) • canMonomial L R (2 * g - 2) p.1.1 p.2.1) 1 1 =
      2 * F 1 1 + 2 * F 0 0 := by
    unfold hermiteTopSymBlock
    have hsets1 :
        Finset.univ.filter (fun S : Finset (Fin 2) => S.card = (1 : Fin 3).1) =
          ({({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} : Finset (Finset (Fin 2))) := by
      decide
    rw [hsets1, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)]
    rw [hpair_val {0} {0}, hpair_val {0} {1}, hpair_val {1} {0}, hpair_val {1} {1}]
    have hc00 : (({0} ∩ {0} : Finset (Fin 2)).card) = 1 ∧
        2 - (({0} ∪ {0} : Finset (Fin 2)).card) = 1 := by decide
    have hc01 : (({0} ∩ {1} : Finset (Fin 2)).card) = 0 ∧
        2 - (({0} ∪ {1} : Finset (Fin 2)).card) = 0 := by decide
    have hc10 : (({1} ∩ {0} : Finset (Fin 2)).card) = 0 ∧
        2 - (({1} ∪ {0} : Finset (Fin 2)).card) = 0 := by decide
    have hc11 : (({1} ∩ {1} : Finset (Fin 2)).card) = 1 ∧
        2 - (({1} ∪ {1} : Finset (Fin 2)).card) = 1 := by decide
    rw [hc00.1, hc00.2, hc01.1, hc01.2, hc10.1, hc10.2, hc11.1, hc11.2]
    norm_cast
    ring
  have hB02_eq :
      hermiteTopSymBlock L h2g u
        (∑ p ∈ canMonIndexSet (2 * g - 2),
          (μ p : ℂ) • canMonomial L R (2 * g - 2) p.1.1 p.2.1) 0 2 =
      F 0 0 := by
    unfold hermiteTopSymBlock
    have hsets0 :
        Finset.univ.filter (fun S : Finset (Fin 2) => S.card = (0 : Fin 3).1) =
          ({∅} : Finset (Finset (Fin 2))) := by
      decide
    have hsets2 :
        Finset.univ.filter (fun S : Finset (Fin 2) => S.card = (2 : Fin 3).1) =
          ({Finset.univ} : Finset (Finset (Fin 2))) := by
      decide
    rw [hsets0, hsets2, Finset.sum_singleton, Finset.sum_singleton, hpair_val ∅ Finset.univ]
    have hc02 : ((∅ ∩ Finset.univ : Finset (Fin 2)).card) = 0 ∧
        2 - ((∅ ∪ Finset.univ : Finset (Fin 2)).card) = 0 := by decide
    rw [hc02.1, hc02.2, Complex.ofReal_re]
  rw [htest_eq] at hpos
  rw [hB11_eq, hB02_eq]
  linarith

/-- Positive case `k = 2` (`codimension 2g - 2`, `2 ≤ g`) of the second half of Question 4.7. -/
theorem question4_7_secondHalf_at_two
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (h2g : 2 ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {α : TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - 2))}
    (hα_can : α ∈ CanonicalCycleSpace L R 2 (2 * g - 2)) :
    IsExtremalConeElement (SymPsef1CanonicalCone L R 2 (2 * g - 2)) α ↔
      (α ∈ SemiCanonicalCone L R 2 (2 * g - 2) ∧
        Matrix.rank (hermiteTopSymBlock L h2g u α) = 1) := by
  have hg : 1 ≤ g := by omega
  refine question4_7_secondHalf_of_realizable L R (by decide : 1 ≤ 2) h2g hB u hu
    (fun v₀ hv₀_ne => ?_) (fun β hβ_semi lam hlam_pos w _hw_ne hB0 => ?_) hα_can
  · let v₁ : Fin 2 → ℝ := v₀ 0
    let v₂ : Fin 2 → ℝ := v₀ 1
    obtain ⟨hp0, hp1, hp2⟩ := polySymCoeff_two_val v₀
    have hv₁_ne : v₁ 0 ≠ 0 ∨ v₁ 1 ≠ 0 := by
      by_contra h0; push Not at h0
      apply hv₀_ne; funext i; fin_cases i
      · exact hp0.trans (by dsimp [v₁] at h0; simp [h0.2])
      · exact hp1.trans (by dsimp [v₁] at h0; simp [h0.1, h0.2])
      · exact hp2.trans (by dsimp [v₁] at h0; simp [h0.1])
    have hv₂_ne : v₂ 0 ≠ 0 ∨ v₂ 1 ≠ 0 := by
      by_contra h0; push Not at h0
      apply hv₀_ne; funext i; fin_cases i
      · exact hp0.trans (by dsimp [v₂] at h0; simp [h0.2])
      · exact hp1.trans (by dsimp [v₂] at h0; simp [h0.1, h0.2])
      · exact hp2.trans (by dsimp [v₂] at h0; simp [h0.1])
    by_cases hdet_ne : det2Vec v₁ v₂ ≠ 0
    · -- Non-proportional factors: place `g - 1` copies of `v₁` and `g - 1` copies of `v₂`.
      let V_vec : Fin (2 * g - 2) → Fin 2 → ℝ :=
        fun m => if m.1 < g - 1 then v₁ else v₂
      let Q := torusIterCupProduct (powerLattice L 2) (2 * g - 2)
        (fun m => rankOneDivisor L R 2 (V_vec m))
      have hQ_mem : Q ∈ SymPsef1CanonicalCone L R 2 (2 * g - 2) := by
        rw [symPsef1Canonical_two_eq_rankOneProductCone L R hg hB (2 * g - 2)]
        refine ⟨1, fun _ => 1, fun _ => V_vec, fun _ => zero_le_one, ?_⟩
        simp [Q]
      let d_wt (σ : Equiv.Perm (Fin (2 * g - 2))) : ℝ :=
        ∏ s : Fin (g - 2),
          (det2Vec (V_vec (σ (dblIdx0 h2g s))) (V_vec (σ (dblIdx1 h2g s)))) ^ 2
      have hcard_half (P_pred : Fin (2 * g - 2) → Prop) [DecidablePred P_pred]
          (heq : P_pred = (fun m : Fin (2 * g - 2) => m.1 < g - 1) ∨
                 P_pred = (fun m : Fin (2 * g - 2) => g - 1 ≤ m.1)) :
          (Finset.univ.filter P_pred).card = g - 1 := by
        rcases heq with rfl | rfl
        · let embL : Fin (g - 1) → Fin (2 * g - 2) := fun t => ⟨t.1, by omega⟩
          have hinjL : Function.Injective embL :=
            fun t₁ t₂ h => Fin.ext (congrArg (Fin.val : Fin (2 * g - 2) → ℕ) h)
          have himgL : (Finset.univ.filter fun m : Fin (2 * g - 2) => m.1 < g - 1) =
              Finset.univ.image embL := by
            ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_image, embL]
            exact ⟨fun h => ⟨⟨m.1, h⟩, Fin.ext rfl⟩, fun ⟨t, ht⟩ => ht ▸ t.2⟩
          rw [himgL, Finset.card_image_of_injective Finset.univ hinjL,
            Finset.card_univ, Fintype.card_fin]
        · let embH : Fin (g - 1) → Fin (2 * g - 2) := fun t => ⟨g - 1 + t.1, by omega⟩
          have hinjH : Function.Injective embH :=
            fun t₁ t₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp [embH] at this; omega)
          have himgH : (Finset.univ.filter fun m : Fin (2 * g - 2) => g - 1 ≤ m.1) =
              Finset.univ.image embH := by
            ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_image, embH]
            exact ⟨fun h => ⟨⟨m.1 - (g - 1), by omega⟩, Fin.ext (by dsimp; omega)⟩,
              fun ⟨t, ht⟩ => by rw [← ht]; dsimp; omega⟩
          rw [himgH, Finset.card_image_of_injective Finset.univ hinjH,
            Finset.card_univ, Fintype.card_fin]
      -- Every `σ` with `d_wt σ ≠ 0` puts one of `{sngIdx 0, sngIdx 1}` in `< g - 1` and one in `≥ g - 1`.
      have hsng_split (σ : Equiv.Perm (Fin (2 * g - 2))) (hd : d_wt σ ≠ 0) :
          ((σ (sngIdx h2g 0)).1 < g - 1 ∧ g - 1 ≤ (σ (sngIdx h2g 1)).1) ∨
          (g - 1 ≤ (σ (sngIdx h2g 0)).1 ∧ (σ (sngIdx h2g 1)).1 < g - 1) := by
        have hdbl_both (s : Fin (g - 2)) :
            (∃ idx_l : Fin (2 * g - 2),
              (idx_l = dblIdx0 h2g s ∨ idx_l = dblIdx1 h2g s) ∧ (σ idx_l).1 < g - 1) ∧
            (∃ idx_h : Fin (2 * g - 2),
              (idx_h = dblIdx0 h2g s ∨ idx_h = dblIdx1 h2g s) ∧ g - 1 ≤ (σ idx_h).1) := by
          have hfac_ne :
              (det2Vec (V_vec (σ (dblIdx0 h2g s))) (V_vec (σ (dblIdx1 h2g s)))) ^ 2 ≠ 0 :=
            fun h0 => hd (Finset.prod_eq_zero (Finset.mem_univ s) h0)
          by_cases h0 : (σ (dblIdx0 h2g s)).1 < g - 1 <;>
            by_cases h1 : (σ (dblIdx1 h2g s)).1 < g - 1
          · exfalso; apply hfac_ne; simp [V_vec, h0, h1, det2Vec_self]
          · exact ⟨⟨dblIdx0 h2g s, Or.inl rfl, h0⟩, ⟨dblIdx1 h2g s, Or.inr rfl, by omega⟩⟩
          · exact ⟨⟨dblIdx1 h2g s, Or.inr rfl, h1⟩, ⟨dblIdx0 h2g s, Or.inl rfl, by omega⟩⟩
          · exfalso; apply hfac_ne; simp [V_vec, h0, h1, det2Vec_self]
        have hnot_both_lt : ¬((σ (sngIdx h2g 0)).1 < g - 1 ∧ (σ (sngIdx h2g 1)).1 < g - 1) := by
          rintro ⟨hl0, hl1⟩
          let f : Fin (g - 2 + 2) → Fin (2 * g - 2) := fun t =>
            if ht0 : t.1 = 0 then σ (sngIdx h2g 0)
            else if ht1 : t.1 = 1 then σ (sngIdx h2g 1)
            else σ (Classical.choose (hdbl_both ⟨t.1 - 2, by omega⟩).1)
          have hf_inj : Function.Injective f := by
            intro t₁ t₂ hEq
            dsimp [f] at hEq
            by_cases h10 : t₁.1 = 0 <;> by_cases h11 : t₁.1 = 1 <;>
              by_cases h20 : t₂.1 = 0 <;> by_cases h21 : t₂.1 = 1
            all_goals try (exfalso; omega)
            · exact Fin.ext (by omega)
            · rw [dite_eq_left h10, dite_eq_right h20, dite_eq_left h21] at hEq
              have hv := congrArg Fin.val (σ.injective hEq); dsimp [sngIdx] at hv; omega
            · rw [dite_eq_left h10, dite_eq_right h20, dite_eq_right h21] at hEq
              have hidx := σ.injective hEq
              rcases (Classical.choose_spec (hdbl_both ⟨t₂.1 - 2, by omega⟩).1).1 with h | h <;>
                (rw [h] at hidx; have hv := congrArg Fin.val hidx;
                 dsimp [sngIdx, dblIdx0, dblIdx1] at hv; omega)
            · rw [dite_eq_right h10, dite_eq_left h11, dite_eq_left h20] at hEq
              have hv := congrArg Fin.val (σ.injective hEq); dsimp [sngIdx] at hv; omega
            · exact Fin.ext (by omega)
            · rw [dite_eq_right h10, dite_eq_left h11, dite_eq_right h20,
                dite_eq_right h21] at hEq
              have hidx := σ.injective hEq
              rcases (Classical.choose_spec (hdbl_both ⟨t₂.1 - 2, by omega⟩).1).1 with h | h <;>
                (rw [h] at hidx; have hv := congrArg Fin.val hidx;
                 dsimp [sngIdx, dblIdx0, dblIdx1] at hv; omega)
            · rw [dite_eq_right h10, dite_eq_right h11, dite_eq_left h20] at hEq
              have hidx := σ.injective hEq
              rcases (Classical.choose_spec (hdbl_both ⟨t₁.1 - 2, by omega⟩).1).1 with h | h <;>
                (rw [h] at hidx; have hv := congrArg Fin.val hidx;
                 dsimp [sngIdx, dblIdx0, dblIdx1] at hv; omega)
            · rw [dite_eq_right h10, dite_eq_right h11, dite_eq_right h20,
                dite_eq_left h21] at hEq
              have hidx := σ.injective hEq
              rcases (Classical.choose_spec (hdbl_both ⟨t₁.1 - 2, by omega⟩).1).1 with h | h <;>
                (rw [h] at hidx; have hv := congrArg Fin.val hidx;
                 dsimp [sngIdx, dblIdx0, dblIdx1] at hv; omega)
            · rw [dite_eq_right h10, dite_eq_right h11, dite_eq_right h20,
                dite_eq_right h21] at hEq
              have hidx := σ.injective hEq
              rcases (Classical.choose_spec (hdbl_both ⟨t₁.1 - 2, by omega⟩).1).1 with ha | ha <;>
                rcases (Classical.choose_spec (hdbl_both ⟨t₂.1 - 2, by omega⟩).1).1 with hb | hb <;>
                (rw [ha, hb] at hidx; have hv := congrArg Fin.val hidx;
                 dsimp [dblIdx0, dblIdx1] at hv; exact Fin.ext (by omega))
          have hsub : Finset.univ.image f ⊆
              Finset.univ.filter (fun m : Fin (2 * g - 2) => m.1 < g - 1) := fun m hm => by
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hm
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp [f]; split_ifs with h0 h1
            · exact hl0
            · exact hl1
            · exact (Classical.choose_spec (hdbl_both ⟨t.1 - 2, by omega⟩).1).2
          have hle := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective Finset.univ hf_inj,
            hcard_half _ (Or.inl rfl), Finset.card_univ, Fintype.card_fin] at hle
          omega
        have hnot_both_ge : ¬(g - 1 ≤ (σ (sngIdx h2g 0)).1 ∧ g - 1 ≤ (σ (sngIdx h2g 1)).1) := by
          rintro ⟨hh0, hh1⟩
          let f : Fin (g - 2 + 2) → Fin (2 * g - 2) := fun t =>
            if ht0 : t.1 = 0 then σ (sngIdx h2g 0)
            else if ht1 : t.1 = 1 then σ (sngIdx h2g 1)
            else σ (Classical.choose (hdbl_both ⟨t.1 - 2, by omega⟩).2)
          have hf_inj : Function.Injective f := by
            intro t₁ t₂ hEq
            dsimp [f] at hEq
            by_cases h10 : t₁.1 = 0 <;> by_cases h11 : t₁.1 = 1 <;>
              by_cases h20 : t₂.1 = 0 <;> by_cases h21 : t₂.1 = 1
            all_goals try (exfalso; omega)
            · exact Fin.ext (by omega)
            · rw [dite_eq_left h10, dite_eq_right h20, dite_eq_left h21] at hEq
              have hv := congrArg Fin.val (σ.injective hEq); dsimp [sngIdx] at hv; omega
            · rw [dite_eq_left h10, dite_eq_right h20, dite_eq_right h21] at hEq
              have hidx := σ.injective hEq
              rcases (Classical.choose_spec (hdbl_both ⟨t₂.1 - 2, by omega⟩).2).1 with h | h <;>
                (rw [h] at hidx; have hv := congrArg Fin.val hidx;
                 dsimp [sngIdx, dblIdx0, dblIdx1] at hv; omega)
            · rw [dite_eq_right h10, dite_eq_left h11, dite_eq_left h20] at hEq
              have hv := congrArg Fin.val (σ.injective hEq); dsimp [sngIdx] at hv; omega
            · exact Fin.ext (by omega)
            · rw [dite_eq_right h10, dite_eq_left h11, dite_eq_right h20,
                dite_eq_right h21] at hEq
              have hidx := σ.injective hEq
              rcases (Classical.choose_spec (hdbl_both ⟨t₂.1 - 2, by omega⟩).2).1 with h | h <;>
                (rw [h] at hidx; have hv := congrArg Fin.val hidx;
                 dsimp [sngIdx, dblIdx0, dblIdx1] at hv; omega)
            · rw [dite_eq_right h10, dite_eq_right h11, dite_eq_left h20] at hEq
              have hidx := σ.injective hEq
              rcases (Classical.choose_spec (hdbl_both ⟨t₁.1 - 2, by omega⟩).2).1 with h | h <;>
                (rw [h] at hidx; have hv := congrArg Fin.val hidx;
                 dsimp [sngIdx, dblIdx0, dblIdx1] at hv; omega)
            · rw [dite_eq_right h10, dite_eq_right h11, dite_eq_right h20,
                dite_eq_left h21] at hEq
              have hidx := σ.injective hEq
              rcases (Classical.choose_spec (hdbl_both ⟨t₁.1 - 2, by omega⟩).2).1 with h | h <;>
                (rw [h] at hidx; have hv := congrArg Fin.val hidx;
                 dsimp [sngIdx, dblIdx0, dblIdx1] at hv; omega)
            · rw [dite_eq_right h10, dite_eq_right h11, dite_eq_right h20,
                dite_eq_right h21] at hEq
              have hidx := σ.injective hEq
              rcases (Classical.choose_spec (hdbl_both ⟨t₁.1 - 2, by omega⟩).2).1 with ha | ha <;>
                rcases (Classical.choose_spec (hdbl_both ⟨t₂.1 - 2, by omega⟩).2).1 with hb | hb <;>
                (rw [ha, hb] at hidx; have hv := congrArg Fin.val hidx;
                 dsimp [dblIdx0, dblIdx1] at hv; exact Fin.ext (by omega))
          have hsub : Finset.univ.image f ⊆
              Finset.univ.filter (fun m : Fin (2 * g - 2) => g - 1 ≤ m.1) := fun m hm => by
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hm
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp [f]; split_ifs with h0 h1
            · exact hh0
            · exact hh1
            · exact (Classical.choose_spec (hdbl_both ⟨t.1 - 2, by omega⟩).2).2
          have hle := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective Finset.univ hf_inj,
            hcard_half _ (Or.inr rfl), Finset.card_univ, Fintype.card_fin] at hle
          omega
        by_cases h0 : (σ (sngIdx h2g 0)).1 < g - 1 <;>
          by_cases h1 : (σ (sngIdx h2g 1)).1 < g - 1
        · exact False.elim (hnot_both_lt ⟨h0, h1⟩)
        · exact Or.inl ⟨h0, by omega⟩
        · exact Or.inr ⟨by omega, h1⟩
        · exact False.elim (hnot_both_ge ⟨by omega, by omega⟩)
      -- Construct witness `σ₀ : Perm (Fin (2 * g - 2))` with `d_wt σ₀ > 0`
      let gF (idx : Fin (2 * g - 2)) : Fin (2 * g - 2) :=
        if h0 : idx.1 = 0 then ⟨0, by omega⟩
        else if h1 : idx.1 = 1 then ⟨g - 1, by omega⟩
        else if (idx.1 - 2) % 2 = 0 then ⟨1 + (idx.1 - 2) / 2, by have := idx.2; omega⟩
        else ⟨g + (idx.1 - 2) / 2, by have := idx.2; omega⟩
      have hgF_inj : Function.Injective gF := by
        intro x y hEq
        have hx := x.2; have hy := y.2
        have hv := congrArg Fin.val hEq
        dsimp [gF] at hv
        split_ifs at hv <;> (dsimp only at hv; exact Fin.ext (by omega))
      let σ₀ : Equiv.Perm (Fin (2 * g - 2)) :=
        Equiv.ofBijective gF ((Fintype.bijective_iff_injective_and_card gF).mpr ⟨hgF_inj, rfl⟩)
      have hd_σ₀_pos : 0 < d_wt σ₀ := by
        refine Finset.prod_pos fun s _ => ?_
        have h0 : σ₀ (dblIdx0 h2g s) = ⟨1 + s.1, by omega⟩ := by
          change gF (dblIdx0 h2g s) = _
          dsimp [gF, dblIdx0]
          split_ifs <;> first | (exfalso; omega) | (exact Fin.ext (by dsimp; omega))
        have h1 : σ₀ (dblIdx1 h2g s) = ⟨g + s.1, by omega⟩ := by
          change gF (dblIdx1 h2g s) = _
          dsimp [gF, dblIdx1]
          split_ifs <;> first | (exfalso; omega) | (exact Fin.ext (by dsimp; omega))
        rw [h0, h1]
        have hlt0 : (⟨1 + s.1, by omega⟩ : Fin (2 * g - 2)).1 < g - 1 := by dsimp; omega
        have hge1 : ¬((⟨g + s.1, by omega⟩ : Fin (2 * g - 2)).1 < g - 1) := by dsimp; omega
        simp only [V_vec, hlt0, hge1, ↓reduceIte]
        exact sq_pos_of_ne_zero hdet_ne
      let C : ℝ := ((2 : ℝ) ^ (g - 2))⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * g - 2)), d_wt σ
      have hC_pos : 0 < C := by
        refine mul_pos (inv_pos.mpr (by positivity)) ?_
        have hle : d_wt σ₀ ≤ ∑ σ : Equiv.Perm (Fin (2 * g - 2)), d_wt σ :=
          Finset.single_le_sum (fun σ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_univ σ₀)
        linarith
      refine ⟨Q, hQ_mem, C, hC_pos, fun i j => ?_⟩
      rw [hermiteTopSymBlock_iterCup_rankOneDivisor L R h2g hB u hu V_vec i j]
      dsimp only [C]
      rw [mul_assoc, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases hd : d_wt σ = 0
      · dsimp only [d_wt] at hd ⊢; rw [hd]; ring
      · have hpoly_eq (k_idx : Fin 3) :
            polySymCoeff 2 (fun r => V_vec (σ (sngIdx h2g r))) k_idx =
              polySymCoeff 2 v₀ k_idx := by
          obtain ⟨hq0, hq1, hq2⟩ := polySymCoeff_two_val (fun r => V_vec (σ (sngIdx h2g r)))
          rcases hsng_split σ hd with ⟨hl0, hh1⟩ | ⟨hh0, hl1⟩
          · have hnh1 : ¬((σ (sngIdx h2g 1)).1 < g - 1) := by omega
            have hv0_eq : V_vec (σ (sngIdx h2g 0)) = v₁ := ite_eq_left hl0
            have hv1_eq : V_vec (σ (sngIdx h2g 1)) = v₂ := ite_eq_right hnh1
            rcases fin3_eq_or k_idx with rfl | rfl | rfl
            · rw [hq0, hp0, hv0_eq, hv1_eq]
            · rw [hq1, hp1, hv0_eq, hv1_eq]
            · rw [hq2, hp2, hv0_eq, hv1_eq]
          · have hnh0 : ¬((σ (sngIdx h2g 0)).1 < g - 1) := by omega
            have hv0_eq : V_vec (σ (sngIdx h2g 0)) = v₂ := ite_eq_right hnh0
            have hv1_eq : V_vec (σ (sngIdx h2g 1)) = v₁ := ite_eq_left hl1
            rcases fin3_eq_or k_idx with rfl | rfl | rfl
            · rw [hq0, hp0, hv0_eq, hv1_eq]; dsimp [v₁, v₂]; ring
            · rw [hq1, hp1, hv0_eq, hv1_eq]; dsimp [v₁, v₂]; ring
            · rw [hq2, hp2, hv0_eq, hv1_eq]; dsimp [v₁, v₂]; ring
        rw [hpoly_eq i, hpoly_eq j]
        dsimp only [d_wt]; ring
    · -- Proportional factors `det2Vec v₁ v₂ = 0`: `v₂ = μ • v₁` (`μ ≠ 0`); use `g` copies of `v₁` and `g - 2` of `v₁⊥`.
      push Not at hdet_ne
      have hprop : ∃ μ : ℝ, μ ≠ 0 ∧ v₂ 0 = μ * v₁ 0 ∧ v₂ 1 = μ * v₁ 1 := by
        rcases hv₁_ne with h10 | h11
        · refine ⟨v₂ 0 / v₁ 0, ?_, by field_simp [h10], ?_⟩
          · intro h0
            have hv20 : v₂ 0 = 0 := (div_eq_zero_iff.mp h0).resolve_right h10
            have hv21 : v₂ 1 = 0 := by
              unfold det2Vec at hdet_ne
              have : v₁ 0 * v₂ 1 = 0 := by rw [hv20] at hdet_ne; linarith
              exact (mul_eq_zero.mp this).resolve_left h10
            rcases hv₂_ne with h | h <;> exact False.elim (h (by assumption))
          · unfold det2Vec at hdet_ne
            field_simp [h10]; linarith
        · refine ⟨v₂ 1 / v₁ 1, ?_, ?_, by field_simp [h11]⟩
          · intro h0
            have hv21 : v₂ 1 = 0 := (div_eq_zero_iff.mp h0).resolve_right h11
            have hv20 : v₂ 0 = 0 := by
              unfold det2Vec at hdet_ne
              have : v₁ 1 * v₂ 0 = 0 := by rw [hv21] at hdet_ne; linarith
              exact (mul_eq_zero.mp this).resolve_left h11
            rcases hv₂_ne with h | h <;> exact False.elim (h (by assumption))
          · unfold det2Vec at hdet_ne
            field_simp [h11]; linarith
      obtain ⟨μ, hμ_ne, hμ0, hμ1⟩ := hprop
      let v₁Perp : Fin 2 → ℝ := ![-v₁ 1, v₁ 0]
      have hv₁_sq_pos : 0 < v₁ 0 ^ 2 + v₁ 1 ^ 2 := by
        rcases hv₁_ne with h | h
        · linarith [sq_pos_of_ne_zero h, sq_nonneg (v₁ 1)]
        · linarith [sq_nonneg (v₁ 0), sq_pos_of_ne_zero h]
      let V_vec : Fin (2 * g - 2) → Fin 2 → ℝ :=
        fun m => if m.1 < g then v₁ else v₁Perp
      let Q := torusIterCupProduct (powerLattice L 2) (2 * g - 2)
        (fun m => rankOneDivisor L R 2 (V_vec m))
      have hQ_mem : Q ∈ SymPsef1CanonicalCone L R 2 (2 * g - 2) := by
        rw [symPsef1Canonical_two_eq_rankOneProductCone L R hg hB (2 * g - 2)]
        refine ⟨1, fun _ => 1, fun _ => V_vec, fun _ => zero_le_one, ?_⟩
        simp [Q]
      let d_wt (σ : Equiv.Perm (Fin (2 * g - 2))) : ℝ :=
        ∏ s : Fin (g - 2),
          (det2Vec (V_vec (σ (dblIdx0 h2g s))) (V_vec (σ (dblIdx1 h2g s)))) ^ 2
      have hsng_both_lt (σ : Equiv.Perm (Fin (2 * g - 2))) (hd : d_wt σ ≠ 0) :
          (σ (sngIdx h2g 0)).1 < g ∧ (σ (sngIdx h2g 1)).1 < g := by
        have hpick (s : Fin (g - 2)) :
            ∃ idx_s : Fin (2 * g - 2),
              (idx_s = dblIdx0 h2g s ∨ idx_s = dblIdx1 h2g s) ∧ g ≤ (σ idx_s).1 := by
          have hfac_ne :
              (det2Vec (V_vec (σ (dblIdx0 h2g s))) (V_vec (σ (dblIdx1 h2g s)))) ^ 2 ≠ 0 :=
            fun h0 => hd (Finset.prod_eq_zero (Finset.mem_univ s) h0)
          by_cases h0 : g ≤ (σ (dblIdx0 h2g s)).1
          · exact ⟨dblIdx0 h2g s, Or.inl rfl, h0⟩
          · by_cases h1 : g ≤ (σ (dblIdx1 h2g s)).1
            · exact ⟨dblIdx1 h2g s, Or.inr rfl, h1⟩
            · exfalso; apply hfac_ne
              have hlt0 : (σ (dblIdx0 h2g s)).1 < g := by omega
              have hlt1 : (σ (dblIdx1 h2g s)).1 < g := by omega
              simp [V_vec, hlt0, hlt1, det2Vec_self]
        have hhigh_card :
            (Finset.univ.filter fun m : Fin (2 * g - 2) => g ≤ m.1).card = g - 2 := by
          let embH : Fin (g - 2) → Fin (2 * g - 2) := fun s => ⟨g + s.1, by omega⟩
          have hinjH : Function.Injective embH :=
            fun s₁ s₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp [embH] at this; omega)
          have himgH : (Finset.univ.filter fun m : Fin (2 * g - 2) => g ≤ m.1) =
              Finset.univ.image embH := by
            ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_image, embH]
            exact ⟨fun h => ⟨⟨m.1 - g, by omega⟩, Fin.ext (by dsimp; omega)⟩,
              fun ⟨s, hs⟩ => by rw [← hs]; dsimp; omega⟩
          rw [himgH, Finset.card_image_of_injective Finset.univ hinjH,
            Finset.card_univ, Fintype.card_fin]
        have hlt_r (r : Fin 2) : (σ (sngIdx h2g r)).1 < g := by
          by_contra hge_r
          let f : Option (Fin (g - 2)) → Fin (2 * g - 2)
            | none => σ (sngIdx h2g r)
            | some s => σ (Classical.choose (hpick s))
          have hf_inj : Function.Injective f := by
            intro o₁ o₂ hEq
            cases o₁ with
            | none =>
                cases o₂ with
                | none => rfl
                | some s₂ =>
                    have hidx := σ.injective hEq
                    rcases (Classical.choose_spec (hpick s₂)).1 with h | h <;>
                      (rw [h] at hidx; have hv := congrArg Fin.val hidx;
                       dsimp [sngIdx, dblIdx0, dblIdx1] at hv; omega)
            | some s₁ =>
                cases o₂ with
                | none =>
                    have hidx := σ.injective hEq
                    rcases (Classical.choose_spec (hpick s₁)).1 with h | h <;>
                      (rw [h] at hidx; have hv := congrArg Fin.val hidx;
                       dsimp [sngIdx, dblIdx0, dblIdx1] at hv; omega)
                | some s₂ =>
                    have hidx := σ.injective hEq
                    congr 1; apply Fin.ext
                    rcases (Classical.choose_spec (hpick s₁)).1 with h1 | h1 <;>
                      rcases (Classical.choose_spec (hpick s₂)).1 with h2 | h2 <;>
                      (rw [h1, h2] at hidx; have hv := congrArg Fin.val hidx;
                       dsimp [dblIdx0, dblIdx1] at hv; omega)
          have hsub : Finset.univ.image f ⊆
              Finset.univ.filter (fun m : Fin (2 * g - 2) => g ≤ m.1) := fun m hm => by
            obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hm
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            cases o with
            | none => dsimp [f]; omega
            | some s => exact (Classical.choose_spec (hpick s)).2
          have hle := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective Finset.univ hf_inj, hhigh_card,
            Finset.card_univ, Fintype.card_option, Fintype.card_fin] at hle
          omega
        exact ⟨hlt_r 0, hlt_r 1⟩
      -- Witness `σ₀` with `d_wt σ₀ > 0`
      let gF (idx : Fin (2 * g - 2)) : Fin (2 * g - 2) :=
        if hlt : idx.1 < 2 then idx
        else if (idx.1 - 2) % 2 = 0 then ⟨2 + (idx.1 - 2) / 2, by have := idx.2; omega⟩
        else ⟨g + (idx.1 - 2) / 2, by have := idx.2; omega⟩
      have hgF_inj : Function.Injective gF := by
        intro x y hEq
        have hx := x.2; have hy := y.2
        have hv := congrArg Fin.val hEq
        dsimp [gF] at hv
        split_ifs at hv <;> (try dsimp only at hv) <;> exact Fin.ext (by omega)
      let σ₀ : Equiv.Perm (Fin (2 * g - 2)) :=
        Equiv.ofBijective gF ((Fintype.bijective_iff_injective_and_card gF).mpr ⟨hgF_inj, rfl⟩)
      have hd_σ₀_pos : 0 < d_wt σ₀ := by
        refine Finset.prod_pos fun s _ => ?_
        have h0 : σ₀ (dblIdx0 h2g s) = ⟨2 + s.1, by omega⟩ := by
          change gF (dblIdx0 h2g s) = _
          dsimp [gF, dblIdx0]
          split_ifs <;> first | (exfalso; omega) | (exact Fin.ext (by dsimp; omega))
        have h1 : σ₀ (dblIdx1 h2g s) = ⟨g + s.1, by omega⟩ := by
          change gF (dblIdx1 h2g s) = _
          dsimp [gF, dblIdx1]
          split_ifs <;> first | (exfalso; omega) | (exact Fin.ext (by dsimp; omega))
        rw [h0, h1]
        have hlt0 : (⟨2 + s.1, by omega⟩ : Fin (2 * g - 2)).1 < g := by dsimp; omega
        have hge1 : ¬((⟨g + s.1, by omega⟩ : Fin (2 * g - 2)).1 < g) := by dsimp; omega
        simp only [V_vec, hlt0, hge1, ↓reduceIte]
        have hdet : det2Vec v₁ v₁Perp = v₁ 0 ^ 2 + v₁ 1 ^ 2 := by
          dsimp [det2Vec, v₁Perp]; ring
        rw [hdet]
        exact sq_pos_of_pos hv₁_sq_pos
      let C : ℝ := ((2 : ℝ) ^ (g - 2))⁻¹ * (μ ^ 2)⁻¹ *
        ∑ σ : Equiv.Perm (Fin (2 * g - 2)), d_wt σ
      have hC_pos : 0 < C := by
        refine mul_pos (mul_pos (inv_pos.mpr (by positivity))
          (inv_pos.mpr (sq_pos_of_ne_zero hμ_ne))) ?_
        have hle : d_wt σ₀ ≤ ∑ σ : Equiv.Perm (Fin (2 * g - 2)), d_wt σ :=
          Finset.single_le_sum (fun σ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_univ σ₀)
        linarith
      refine ⟨Q, hQ_mem, C, hC_pos, fun i j => ?_⟩
      rw [hermiteTopSymBlock_iterCup_rankOneDivisor L R h2g hB u hu V_vec i j]
      have hsum_eq :
          (∑ σ : Equiv.Perm (Fin (2 * g - 2)),
            (∏ s : Fin (g - 2),
              (det2Vec (V_vec (σ (dblIdx0 h2g s))) (V_vec (σ (dblIdx1 h2g s)))) ^ 2) *
            polySymCoeff 2 (fun r => V_vec (σ (sngIdx h2g r))) i *
            polySymCoeff 2 (fun r => V_vec (σ (sngIdx h2g r))) j) =
          ∑ σ : Equiv.Perm (Fin (2 * g - 2)),
            d_wt σ * ((μ ^ 2)⁻¹ * polySymCoeff 2 v₀ i * polySymCoeff 2 v₀ j) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hd : d_wt σ = 0
        · dsimp only [d_wt] at hd ⊢; rw [hd]; ring
        · obtain ⟨hl0, hl1⟩ := hsng_both_lt σ hd
          have hpoly_scale (k_idx : Fin 3) :
              polySymCoeff 2 v₀ k_idx =
                μ * polySymCoeff 2 (fun r => V_vec (σ (sngIdx h2g r))) k_idx := by
            obtain ⟨hq0, hq1, hq2⟩ := polySymCoeff_two_val (fun r => V_vec (σ (sngIdx h2g r)))
            have hv0_eq : V_vec (σ (sngIdx h2g 0)) = v₁ := ite_eq_left hl0
            have hv1_eq : V_vec (σ (sngIdx h2g 1)) = v₁ := ite_eq_left hl1
            rcases fin3_eq_or k_idx with rfl | rfl | rfl
            · rw [hp0, hq0, hv0_eq, hv1_eq]; change v₁ 1 * v₂ 1 = _; rw [hμ1]; ring
            · rw [hp1, hq1, hv0_eq, hv1_eq]; change v₁ 0 * v₂ 1 + v₁ 1 * v₂ 0 = _
              rw [hμ0, hμ1]; ring
            · rw [hp2, hq2, hv0_eq, hv1_eq]; change v₁ 0 * v₂ 0 = _; rw [hμ0]; ring
          rw [hpoly_scale i, hpoly_scale j]
          dsimp only [d_wt]
          field_simp [hμ_ne]
      rw [hsum_eq, ← Finset.sum_mul]
      dsimp only [C]
      ring
  · -- Factorization of `w : Fin 3 → ℝ` from `0 ≤ w 1 ^ 2 - 4 * w 0 * w 2`
    have hdisc_B := hermiteTopSymBlock_two_discriminant_nonneg L R h2g hB u hu hβ_semi
    rw [hB0 1 1, hB0 0 2] at hdisc_B
    have hdisc : 0 ≤ w 1 ^ 2 - 4 * w 0 * w 2 := by
      have hmul : 0 ≤ lam * (w 1 ^ 2 - 4 * w 0 * w 2) := by linarith
      nlinarith
    let s := Real.sqrt (w 1 ^ 2 - 4 * w 0 * w 2)
    have hs_sq : s ^ 2 = w 1 ^ 2 - 4 * w 0 * w 2 := Real.sq_sqrt hdisc
    by_cases hw2 : w 2 ≠ 0
    · let v : Fin 2 → Fin 2 → ℝ :=
        ![![w 2, (w 1 + s) / 2], ![1, (w 1 - s) / (2 * w 2)]]
      obtain ⟨hp0, hp1, hp2⟩ := polySymCoeff_two_val v
      refine ⟨v, fun i => ?_⟩
      rcases fin3_eq_or i with rfl | rfl | rfl
      · rw [hp0]
        dsimp [v]
        have hcalc : ((w 1 + s) / 2) * ((w 1 - s) / (2 * w 2)) =
            (w 1 ^ 2 - s ^ 2) / (4 * w 2) := by ring
        rw [hcalc, hs_sq]
        field_simp [hw2]; ring
      · rw [hp1]; dsimp [v]; field_simp [hw2]; ring
      · rw [hp2]; dsimp [v]; ring
    · push Not at hw2
      by_cases hw1 : w 1 ≠ 0
      · let v : Fin 2 → Fin 2 → ℝ := ![![w 1, w 0], ![0, 1]]
        obtain ⟨hp0, hp1, hp2⟩ := polySymCoeff_two_val v
        refine ⟨v, fun i => ?_⟩
        rcases fin3_eq_or i with rfl | rfl | rfl
        · rw [hp0]; dsimp [v]; ring
        · rw [hp1]; dsimp [v]; ring
        · rw [hp2, hw2]; dsimp [v]; ring
      · push Not at hw1
        let v : Fin 2 → Fin 2 → ℝ := ![![0, w 0], ![0, 1]]
        obtain ⟨hp0, hp1, hp2⟩ := polySymCoeff_two_val v
        refine ⟨v, fun i => ?_⟩
        rcases fin3_eq_or i with rfl | rfl | rfl
        · rw [hp0]; dsimp [v]; ring
        · rw [hp1, hw1]; dsimp [v]; ring
        · rw [hp2, hw2]; dsimp [v]; ring

end TruthMines.Results.AbelianCyclePositivityCones

end
