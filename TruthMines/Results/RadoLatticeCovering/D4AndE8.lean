module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TruthMines.Core.Geometry.RadoBallCovering
public import TruthMines.Core.Geometry.QuaternionRotation
public import TruthMines.Results.RadoLatticeCovering.ConeVolume
public import TruthMines.Results.RadoLatticeCovering.GeneralBound

/-!
# Explicit Record Lower Bounds for Radó's Covering Problem in `ℝ⁴` (`D₄`) and `ℝ⁸` (`E₈`)

This module instantiates the general-dimension shrunken-lattice engine
(`unitBallCoveringRatio_of_shrunkenLattice`) on the two optimal lattice sphere-packing root
lattices `D₄` (Hurwitz lattice, kissing number `24`) and `E₈` (kissing number `240`, optimal
among all 8D sphere packings by Viazovska 2017), proving:

- **4D `D₄` Hurwitz lattice record** (at spacing `s = 39 / 10`):
  `π² / 256 < 413 / 10000 = 0.0413 ≤ f(B⁴) ≤ 1 / 16`
  (`unitBallCoveringRatio_4_413_10000`, `d4_bound_lt_413_10000`, `rado_4d_beats_d4`),
  a `+7.12%` gain over the classical Blichfeldt–`D₄` bound `π² / 256 ≈ 0.038553` that settles
  the open `#frontier` question `TruthMines.Results.RadoBallCovering.RadoUnitBalls4DBeatsD4`.
- **8D `E₈` root lattice record** (at spacing `s = 27 / 7`):
  `π⁴ / 98304 < 126 / 100000 = 0.00126 ≤ f(B⁸) ≤ 1 / 256`
  (`unitBallCoveringRatio_8_126_100000`, `e8_bound_lt_126_100000`, `rado_8d_beats_e8`),
  a `+27.16%` gain over the classical Blichfeldt–`E₈` bound `π⁴ / 98304 ≈ 0.0009909`.

Both kissing sets are constructed and proved exact structurally (zero brute-force enumeration):
- `twoSupportRoots m v` builds all `C(m, 2) * 4` vectors of shape `(±v, ±v, 0^{m-2})` (`24` for
  `D₄`, `112` even roots for `E₈`).
- `e8OddRoots` builds the `2⁷ = 128` half-integer parity roots of `E₈` via a bijection from
  `Fin 7 → Bool`.
- Both lattice determinants (`s⁴ / 2` and `s⁸ / 16`) follow directly from lower-triangular basis
  matrices via `Matrix.det_of_isLowerTriangular`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace TruthMines.Results.RadoLatticeCovering

open MeasureTheory Set Finset
open scoped Matrix BigOperators Nat
open TruthMines.Core.Geometry.RadoCovering
  (intVec UnitBallCoveringRatio radoUnitBallConstant unitBallCoveringRatio_mono
    le_radoUnitBallConstant)
open TruthMines.Core.Geometry.QuaternionRotation
  (volume_closedBall_three_one volume_closedBall_four_one)

/-! ## Exact unit-ball volumes in dimensions 3, 4, 7, 8 -/

theorem unitBallVol_3 : unitBallVol 3 = 4 / 3 * Real.pi := by
  unfold unitBallVol
  rw [volume_closedBall_three_one, ENNReal.toReal_ofReal (by positivity)]

theorem unitBallVol_4 : unitBallVol 4 = Real.pi ^ 2 / 2 := by
  unfold unitBallVol
  rw [volume_closedBall_four_one, ENNReal.toReal_ofReal (by positivity)]

theorem unitBallVol_7 : unitBallVol 7 = 16 / 105 * Real.pi ^ 3 := by
  unfold unitBallVol
  have hvol := InnerProductSpace.volume_closedBall_of_dim_odd (E := EuclideanSpace ℝ (Fin 7))
    (k := 3) (by simp) 0 1
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 7)) = 7 := by simp
  rw [hfin] at hvol
  have hdf : ((7 : ℕ)‼ : ℝ) = 105 := by
    have : (7 : ℕ)‼ = 105 := by decide
    exact_mod_cast this
  rw [hvol]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, hdf]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

theorem unitBallVol_8 : unitBallVol 8 = Real.pi ^ 4 / 24 := by
  unfold unitBallVol
  have hvol := InnerProductSpace.volume_closedBall_of_dim_even (E := EuclideanSpace ℝ (Fin 8))
    (k := 4) (by simp) 0 1
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 8)) = 8 := by simp
  rw [hfin] at hvol
  have hf : ((4 : ℕ)! : ℝ) = 24 := by
    have : (4 : ℕ)! = 24 := by decide
    exact_mod_cast this
  rw [hvol]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, hf]
  rw [ENNReal.toReal_ofReal (by positivity)]

/-! ## Generic two-support root family `(±v, ±v, 0^{m-2})` -/

def orderedPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)

def mkTwoSupport (m : ℕ) (v : ℤ) (x : (Fin m × Fin m) × Bool × Bool) : Fin m → ℤ :=
  fun k =>
    if k = x.1.1 then (if x.2.1 then v else -v)
    else if k = x.1.2 then (if x.2.2 then v else -v)
    else 0

def twoSupportRoots (m : ℕ) (v : ℤ) : Finset (Fin m → ℤ) :=
  ((orderedPairs m) ×ˢ (Finset.univ : Finset (Bool × Bool))).image (mkTwoSupport m v)

private theorem mkTwoSupport_injOn {m : ℕ} {v : ℤ} (hv : v ≠ 0) :
    Set.InjOn (mkTwoSupport m v)
      (((orderedPairs m) ×ˢ (Finset.univ : Finset (Bool × Bool)) :
        Finset ((Fin m × Fin m) × Bool × Bool)) : Set ((Fin m × Fin m) × Bool × Bool)) := by
  rintro ⟨⟨i₁, j₁⟩, b₁, c₁⟩ h1 ⟨⟨i₂, j₂⟩, b₂, c₂⟩ h2 heq
  have hij₁ : i₁ < j₁ := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
  have hij₂ : i₂ < j₂ := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
  have hsupp : ∀ (i j : Fin m) (b c : Bool) (k : Fin m), i < j →
      (mkTwoSupport m v ((i, j), b, c) k ≠ 0 ↔ k = i ∨ k = j) := by
    intro i j b c k hij
    dsimp only [mkTwoSupport]
    by_cases hki : k = i
    · subst hki; cases b <;> simp [hv]
    · by_cases hkj : k = j
      · subst hkj; cases c <;> simp [hki, hv]
      · simp [hki, hkj]
  have hi₁_mem : i₁ = i₂ ∨ i₁ = j₂ := by
    have hne : mkTwoSupport m v ((i₁, j₁), b₁, c₁) i₁ ≠ 0 :=
      (hsupp i₁ j₁ b₁ c₁ i₁ hij₁).mpr (Or.inl rfl)
    rw [heq] at hne
    exact (hsupp i₂ j₂ b₂ c₂ i₁ hij₂).mp hne
  have hj₁_mem : j₁ = i₂ ∨ j₁ = j₂ := by
    have hne : mkTwoSupport m v ((i₁, j₁), b₁, c₁) j₁ ≠ 0 :=
      (hsupp i₁ j₁ b₁ c₁ j₁ hij₁).mpr (Or.inr rfl)
    rw [heq] at hne
    exact (hsupp i₂ j₂ b₂ c₂ j₁ hij₂).mp hne
  have hi_eq : i₁ = i₂ := by
    rcases hi₁_mem with h12 | h12
    · exact h12
    · rcases hj₁_mem with h21 | h22
      · rw [h12, h21] at hij₁
        exact (lt_asymm hij₁ hij₂).elim
      · rw [h12, h22] at hij₁
        exact (lt_irrefl j₂ hij₁).elim
  subst hi_eq
  have hj_eq : j₁ = j₂ := by
    rcases hj₁_mem with h | h
    · exact (ne_of_gt hij₁ h).elim
    · exact h
  subst hj_eq
  have hb : b₁ = b₂ := by
    have hval := congr_fun heq i₁
    dsimp only [mkTwoSupport] at hval
    simp only [↓reduceIte] at hval
    cases b₁ <;> cases b₂
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at hval; omega
    · simp only [Bool.false_eq_true, ↓reduceIte] at hval; omega
    · rfl
  have hc : c₁ = c₂ := by
    have hval := congr_fun heq j₁
    dsimp only [mkTwoSupport] at hval
    simp only [ne_of_gt hij₁, ↓reduceIte] at hval
    cases c₁ <;> cases c₂
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at hval; omega
    · simp only [Bool.false_eq_true, ↓reduceIte] at hval; omega
    · rfl
  subst hb hc
  rfl

private theorem card_twoSupportRoots {m : ℕ} {v : ℤ} (hv : v ≠ 0) :
    (twoSupportRoots m v).card = (orderedPairs m).card * 4 := by
  unfold twoSupportRoots
  rw [Finset.card_image_of_injOn (mkTwoSupport_injOn hv), Finset.card_product]
  simp

private theorem sum_sq_of_mem_twoSupportRoots {m : ℕ} {v : ℤ} {w : Fin m → ℤ}
    (hw : w ∈ twoSupportRoots m v) :
    ∑ k : Fin m, (w k) ^ 2 = 2 * v ^ 2 := by
  rcases Finset.mem_image.mp hw with ⟨⟨⟨i, j⟩, b, c⟩, hx, rfl⟩
  have hij : i < j := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
  have hsplit : ∑ k : Fin m, (mkTwoSupport m v ((i, j), b, c) k) ^ 2 =
      (mkTwoSupport m v ((i, j), b, c) i) ^ 2 + (mkTwoSupport m v ((i, j), b, c) j) ^ 2 := by
    have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (ne_of_lt hij)]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [mkTwoSupport, hk.1, hk.2]
  rw [hsplit]
  dsimp only [mkTwoSupport]
  simp only [↓reduceIte, ne_of_gt hij]
  cases b <;> cases c <;> simp <;> ring

private theorem dvd_coord_of_mem_twoSupportRoots {m : ℕ} {v : ℤ} {w : Fin m → ℤ}
    (hw : w ∈ twoSupportRoots m v) (k : Fin m) : v ∣ w k := by
  rcases Finset.mem_image.mp hw with ⟨⟨⟨i, j⟩, b, c⟩, _, rfl⟩
  dsimp only [mkTwoSupport]
  by_cases hki : k = i
  · rw [ite_eq_left hki]; cases b <;> simp
  · rw [ite_eq_right hki]
    by_cases hkj : k = j
    · rw [ite_eq_left hkj]; cases c <;> simp
    · rw [ite_eq_right hkj]; exact dvd_zero v

private theorem sum_dvd_of_mem_twoSupportRoots {m : ℕ} {v : ℤ} {w : Fin m → ℤ}
    (hw : w ∈ twoSupportRoots m v) : 2 * v ∣ ∑ k : Fin m, w k := by
  rcases Finset.mem_image.mp hw with ⟨⟨⟨i, j⟩, b, c⟩, hx, rfl⟩
  have hij : i < j := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
  have hsplit : ∑ k : Fin m, mkTwoSupport m v ((i, j), b, c) k =
      mkTwoSupport m v ((i, j), b, c) i + mkTwoSupport m v ((i, j), b, c) j := by
    have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (ne_of_lt hij)]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [mkTwoSupport, hk.1, hk.2]
  rw [hsplit]
  dsimp only [mkTwoSupport]
  simp only [↓reduceIte, ne_of_gt hij]
  cases b <;> cases c
  · exact ⟨-1, by simp; ring⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp; ring⟩

private theorem mem_twoSupportRoots_of_sum_sq {m : ℕ} {v : ℤ} (hv : 0 < v) {w : Fin m → ℤ}
    (hdvd : ∀ k : Fin m, v ∣ w k) (hsq : ∑ k : Fin m, (w k) ^ 2 = 2 * v ^ 2) :
    w ∈ twoSupportRoots m v := by
  let a : Fin m → ℤ := fun k => w k / v
  have hwa : ∀ k : Fin m, w k = v * a k := fun k =>
    (Int.mul_ediv_cancel' (hdvd k)).symm
  have ha_sum : ∑ k : Fin m, (a k) ^ 2 = 2 := by
    have h1 : ∑ k : Fin m, (w k) ^ 2 = v ^ 2 * ∑ k : Fin m, (a k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hwa k]; ring
    have hv2 : 0 < v ^ 2 := sq_pos_of_pos hv
    nlinarith
  have ha_le : ∀ k : Fin m, (a k) ^ 2 ≤ 2 := by
    intro k
    have hle : (a k) ^ 2 ≤ ∑ j : Fin m, (a j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ k)
    omega
  have ha_vals : ∀ k : Fin m, a k = 0 ∨ a k = 1 ∨ a k = -1 := by
    intro k
    have h2 := ha_le k
    have hlt2 : a k < 2 := by by_contra h; nlinarith
    have hgt2 : -2 < a k := by by_contra h; nlinarith
    omega
  let S : Finset (Fin m) := Finset.univ.filter (fun k => a k ≠ 0)
  have hS_card : S.card = 2 := by
    have hsum_eq : (S.card : ℤ) = ∑ k : Fin m, (a k) ^ 2 := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases ha_vals k with h | h | h <;> simp [h]
    omega
  obtain ⟨i₀, j₀, hij_ne, hS_eq⟩ := Finset.card_eq_two.mp hS_card
  have hpair : ∃ i j : Fin m, i < j ∧ S = {i, j} := by
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · exact ⟨i₀, j₀, hlt, hS_eq⟩
    · exact ⟨j₀, i₀, hgt, by rw [hS_eq, Finset.pair_comm]⟩
  obtain ⟨i, j, hij, hSij⟩ := hpair
  have hi_ne : a i ≠ 0 := by
    have : i ∈ S := by rw [hSij]; simp
    exact (Finset.mem_filter.mp this).2
  have hj_ne : a j ≠ 0 := by
    have : j ∈ S := by rw [hSij]; simp
    exact (Finset.mem_filter.mp this).2
  have hi_pm : a i = 1 ∨ a i = -1 := by
    rcases ha_vals i with h | h | h
    · exact (hi_ne h).elim
    · exact Or.inl h
    · exact Or.inr h
  have hj_pm : a j = 1 ∨ a j = -1 := by
    rcases ha_vals j with h | h | h
    · exact (hj_ne h).elim
    · exact Or.inl h
    · exact Or.inr h
  refine Finset.mem_image.mpr
    ⟨((i, j), decide (a i = 1), decide (a j = 1)),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, Finset.mem_univ _⟩,
      ?_⟩
  funext k
  rw [hwa k]
  dsimp only [mkTwoSupport]
  by_cases hki : k = i
  · subst hki
    rcases hi_pm with h | h <;> simp [h]
  · by_cases hkj : k = j
    · subst hkj
      rcases hj_pm with h | h <;> simp [hki, h]
    · have hk_notS : k ∉ S := by rw [hSij]; simp [hki, hkj]
      have hk0 : a k = 0 := by
        by_contra hne
        exact hk_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      simp [hki, hkj, hk0]

/-! ## 4D Hurwitz `D₄` lattice (`s = 39 / 10`, kissing number `24`, bound `413 / 10000`) -/

/-- Integer lower-triangular basis map `ℤ⁴ → D₄ ⊂ ℤ⁴`:
`(z₀, z₁, z₂, z₃) ↦ (z₀, z₀ + z₁, z₁ + z₂, z₂ + 2 z₃)`. -/
def d4Int (z : Fin 4 → ℤ) : Fin 4 → ℤ := fun i =>
  match i with
  | 0 => z 0
  | 1 => z 0 + z 1
  | 2 => z 1 + z 2
  | 3 => z 2 + 2 * z 3

/-- Integer inverse of `d4Int` on `D₄ = {w ∈ ℤ⁴ | 2 ∣ ∑ wᵢ}`. -/
def d4Inv (w : Fin 4 → ℤ) : Fin 4 → ℤ := fun i =>
  match i with
  | 0 => w 0
  | 1 => w 1 - w 0
  | 2 => w 2 - w 1 + w 0
  | 3 => (w 3 - w 2 + w 1 - w 0) / 2

private theorem d4Inv_d4Int (z : Fin 4 → ℤ) : d4Inv (d4Int z) = z := by
  funext i
  fin_cases i <;> simp [d4Inv, d4Int] <;> omega

private theorem d4Int_d4Inv {w : Fin 4 → ℤ} (heven : 2 ∣ ∑ i : Fin 4, w i) :
    d4Int (d4Inv w) = w := by
  rw [Fin.sum_univ_four] at heven
  rcases heven with ⟨k, hk⟩
  funext i
  fin_cases i
  · simp [d4Int, d4Inv]
  · simp [d4Int, d4Inv]
  · simp [d4Int, d4Inv]
  · simp [d4Int, d4Inv]; omega

private theorem d4Int_sum_even (z : Fin 4 → ℤ) : 2 ∣ ∑ i : Fin 4, d4Int z i := by
  rw [Fin.sum_univ_four]
  refine ⟨z 0 + z 1 + z 2 + z 3, ?_⟩
  simp only [d4Int]
  ring

private theorem d4Int_sum_sq_even (z : Fin 4 → ℤ) : 2 ∣ ∑ i : Fin 4, (d4Int z i) ^ 2 := by
  have heven := d4Int_sum_even z
  rw [Fin.sum_univ_four] at heven ⊢
  rcases heven with ⟨k, hk⟩
  have hmod : ∀ a : ℤ, a ^ 2 % 2 = a % 2 := fun a => by
    have : a ^ 2 - a = a * (a - 1) := by ring
    rcases Int.emod_two_eq_zero_or_one a with h | h <;>
      simp [pow_two, Int.mul_emod, h]
  have hsum_mod : (d4Int z 0 ^ 2 + d4Int z 1 ^ 2 + d4Int z 2 ^ 2 + d4Int z 3 ^ 2) % 2 = 0 := by
    have h0 := hmod (d4Int z 0)
    have h1 := hmod (d4Int z 1)
    have h2 := hmod (d4Int z 2)
    have h3 := hmod (d4Int z 3)
    omega
  exact Int.dvd_of_emod_eq_zero hsum_mod

/-- The shrunken `D₄(s)` Hurwitz lattice equivalence in `ℝ⁴` with minimal nonzero length `s`
and covolume `s⁴ / 2`. -/
def d4Equiv (s : ℝ) (hs : 0 < s) :
    EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let c : ℝ := s / √2
  have hc : c ≠ 0 := div_ne_zero hs.ne' (Real.sqrt_pos.mpr (by norm_num)).ne'
  let f : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun x => WithLp.toLp 2 fun i : Fin 4 =>
        match i with
        | 0 => c * x.ofLp 0
        | 1 => c * (x.ofLp 0 + x.ofLp 1)
        | 2 => c * (x.ofLp 1 + x.ofLp 2)
        | 3 => c * (x.ofLp 2 + 2 * x.ofLp 3)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp <;> ring }
  let g : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun y => WithLp.toLp 2 fun i : Fin 4 =>
        match i with
        | 0 => c⁻¹ * y.ofLp 0
        | 1 => c⁻¹ * (y.ofLp 1 - y.ofLp 0)
        | 2 => c⁻¹ * (y.ofLp 2 - y.ofLp 1 + y.ofLp 0)
        | 3 => c⁻¹ * ((y.ofLp 3 - y.ofLp 2 + y.ofLp 1 - y.ofLp 0) / 2)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp <;> ring }
  (LinearEquiv.ofLinearMap f g
    (LinearMap.ext fun y => by
      ext i; fin_cases i <;> simp [f, g] <;> field_simp [hc] <;> ring)
    (LinearMap.ext fun x => by
      ext i; fin_cases i <;> simp [f, g] <;> field_simp [hc] <;> ring)).toContinuousLinearEquiv

private theorem d4Equiv_intVec (s : ℝ) (hs : 0 < s) (z : Fin 4 → ℤ) (i : Fin 4) :
    (d4Equiv s hs (intVec z)).ofLp i = (s / √2) * (d4Int z i : ℝ) := by
  fin_cases i <;> simp [d4Equiv, intVec, d4Int]

theorem norm_sq_d4Equiv_intVec (s : ℝ) (hs : 0 < s) (z : Fin 4 → ℤ) :
    ‖d4Equiv s hs (intVec z)‖ ^ 2 = (s ^ 2 / 2) * ∑ i : Fin 4, ((d4Int z i : ℝ) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    ∑ i : Fin 4, ‖(d4Equiv s hs (intVec z)).ofLp i‖ ^ 2
        = ∑ i : Fin 4, (s / √2) ^ 2 * (d4Int z i : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [d4Equiv_intVec, Real.norm_eq_abs, sq_abs, mul_pow]
    _ = (s ^ 2 / 2) * ∑ i : Fin 4, ((d4Int z i : ℝ) ^ 2) := by
          rw [← Finset.mul_sum, div_pow, hsq2]

theorem abs_det_d4Equiv (s : ℝ) (hs : 0 < s) :
    |LinearMap.det (d4Equiv s hs :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))| = s ^ 4 / 2 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    LinearMap.toMatrix b b (d4Equiv s hs : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
  have hdet_eq : LinearMap.det (d4Equiv s hs :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = M.det :=
    (LinearMap.det_toMatrix b _).symm
  have hlt : M.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    dsimp only [M, b]
    rw [LinearMap.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    fin_cases i
    · have h0j : (0 : Fin 4) ≠ j := ne_of_lt hij
      simp [d4Equiv, h0j]
    · have h0j : (0 : Fin 4) ≠ j := ne_of_lt (lt_trans (by decide : (0 : Fin 4) < 1) hij)
      have h1j : (1 : Fin 4) ≠ j := ne_of_lt hij
      simp [d4Equiv, h0j, h1j]
    · have h1j : (1 : Fin 4) ≠ j := ne_of_lt (lt_trans (by decide : (1 : Fin 4) < 2) hij)
      have h2j : (2 : Fin 4) ≠ j := ne_of_lt hij
      simp [d4Equiv, h1j, h2j]
    · exact absurd hij (not_lt_of_ge (Fin.le_last j))
  have hM_det : M.det = s ^ 4 / 2 := by
    rw [Matrix.det_of_isLowerTriangular M hlt, Fin.prod_univ_four]
    have hdiag : ∀ i : Fin 4, M i i =
        match i with
        | 0 => s / √2
        | 1 => s / √2
        | 2 => s / √2
        | 3 => s / √2 * 2 := by
      intro i
      dsimp only [M, b]
      rw [LinearMap.toMatrix_apply]
      simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
      fin_cases i <;> simp [d4Equiv]
    rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3]
    have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpow4 : (√2 : ℝ) ^ 4 = 4 := by
      calc (√2 : ℝ) ^ 4 = ((√2 : ℝ) ^ 2) ^ 2 := by ring
        _ = 4 := by rw [hsq2]; norm_num
    have hne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
    nlinarith [hpow4]
  rw [hdet_eq, hM_det, abs_of_pos (by positivity)]

/-- The `24` integer-basis kissing vectors of `D₄`. -/
def d4Kissing24 : Finset (Fin 4 → ℤ) :=
  (twoSupportRoots 4 1).image d4Inv

theorem card_d4Kissing24 : d4Kissing24.card = 24 := by
  unfold d4Kissing24
  have hinj : Set.InjOn d4Inv (twoSupportRoots 4 1 : Set (Fin 4 → ℤ)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 := d4Int_d4Inv (by simpa using sum_dvd_of_mem_twoSupportRoots hw₁)
    have h2 := d4Int_d4Inv (by simpa using sum_dvd_of_mem_twoSupportRoots hw₂)
    rw [← h1, ← h2, heq]
  rw [Finset.card_image_of_injOn hinj, card_twoSupportRoots (by decide : (1 : ℤ) ≠ 0)]
  have hpairs : (orderedPairs 4).card = 6 := by decide
  rw [hpairs]

theorem norm_d4Equiv_kissing24 (s : ℝ) (hs : 0 < s) {u : Fin 4 → ℤ} (hu : u ∈ d4Kissing24) :
    ‖d4Equiv s hs (intVec u)‖ = s := by
  rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
  have heven : 2 ∣ ∑ i : Fin 4, w i := by simpa using sum_dvd_of_mem_twoSupportRoots hw
  have hsq_int : ∑ i : Fin 4, (w i) ^ 2 = 2 := by
    simpa using sum_sq_of_mem_twoSupportRoots hw
  have hsq_real : ∑ i : Fin 4, ((d4Int (d4Inv w) i : ℝ) ^ 2) = 2 := by
    rw [d4Int_d4Inv heven]
    exact_mod_cast hsq_int
  have hnsq : ‖d4Equiv s hs (intVec (d4Inv w))‖ ^ 2 = s ^ 2 := by
    rw [norm_sq_d4Equiv_intVec s hs, hsq_real]
    ring
  nlinarith [norm_nonneg (d4Equiv s hs (intVec (d4Inv w))), hs]

theorem d4_close_step_mem_kissing24 {s : ℝ} (hs3 : 3 < s) {z : Fin 4 → ℤ}
    (hz : z ≠ 0) (hle : ‖d4Equiv s (by linarith) (intVec z)‖ ≤ 4) :
    z ∈ d4Kissing24 := by
  have hs : 0 < s := by linarith
  have hsq_le : ‖d4Equiv s hs (intVec z)‖ ^ 2 ≤ 16 := by
    nlinarith [norm_nonneg (d4Equiv s hs (intVec z))]
  rw [norm_sq_d4Equiv_intVec s hs] at hsq_le
  set S : ℤ := ∑ i : Fin 4, (d4Int z i) ^ 2
  have hS_real : (S : ℝ) = ∑ i : Fin 4, ((d4Int z i : ℝ) ^ 2) := by
    dsimp only [S]; push_cast; rfl
  rw [← hS_real] at hsq_le
  have hS_pos : 0 < S := by
    have hnn : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
    refine lt_of_le_of_ne hnn ?_
    intro h0
    apply hz
    have hw0 : d4Int z = 0 := by
      funext i
      have hi_le : (d4Int z i) ^ 2 ≤ S :=
        Finset.single_le_sum (fun j _ => sq_nonneg (d4Int z j)) (Finset.mem_univ i)
      have hi_nn : 0 ≤ (d4Int z i) ^ 2 := sq_nonneg (d4Int z i)
      have hi0 : (d4Int z i) ^ 2 = 0 := by omega
      exact sq_eq_zero_iff.mp hi0
    have := congr_arg d4Inv hw0
    rw [d4Inv_d4Int] at this
    rw [this]
    funext i; fin_cases i <;> simp [d4Inv]
  have hS_lt4 : S < 4 := by
    by_contra hge
    push Not at hge
    have hge_r : (4 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hge
    nlinarith
  have hS_even : 2 ∣ S := d4Int_sum_sq_even z
  have hS_eq2 : S = 2 := by
    rcases hS_even with ⟨k, hk⟩
    omega
  have hw_mem : d4Int z ∈ twoSupportRoots 4 1 :=
    mem_twoSupportRoots_of_sum_sq (by decide : (0 : ℤ) < 1) (fun _ => one_dvd _)
      (by simpa [S] using hS_eq2)
  exact Finset.mem_image.mpr ⟨d4Int z, hw_mem, d4Inv_d4Int z⟩

/-- **Explicit 4D `D₄` Record (`413 / 10000 = 0.0413`, `+7.12%` over Blichfeldt–`D₄`)**:
every finite collection of closed unit balls in `ℝ⁴` contains a pairwise-disjoint subcollection
covering at least `413 / 10000` of the total union volume. -/
theorem unitBallCoveringRatio_4_413_10000 : UnitBallCoveringRatio 4 (413 / 10000) := by
  have hs3 : (3 : ℝ) < 39 / 10 := by norm_num
  have hs4 : (39 / 10 : ℝ) < 4 := by norm_num
  have hs0 : (0 : ℝ) < 39 / 10 := by norm_num
  have hcov := unitBallCoveringRatio_of_shrunkenLattice (d := 3)
    (d4Equiv (39 / 10) hs0) hs3 hs4 d4Kissing24
    (fun z hz hle => d4_close_step_mem_kissing24 hs3 hz hle)
    (fun u hu => norm_d4Equiv_kissing24 (39 / 10) hs0 hu)
  refine unitBallCoveringRatio_mono ?_ hcov
  rw [card_d4Kissing24, abs_det_d4Equiv (39 / 10) hs0, unitBallVol_4]
  -- Bound `closedShellPenalty 3 (39 / 10)` using explicit rational sqrt bounds and `π > 3.1415`.
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hvol_ratio : unitBallVol 3 / unitBallVol 4 = 8 / (3 * Real.pi) := by
    rw [unitBallVol_3, unitBallVol_4]
    field_simp [hpi_pos.ne']
    ring
  have hslope : capSlope (39 / 10 : ℝ) = 100 / 117 := by unfold capSlope; norm_num
  have hsq_2K : √(2 * (100 / 117 : ℝ)) ≤ 131 / 100 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq_K : √(100 / 117 : ℝ) ≤ 925 / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq_2 : √(2 : ℝ) ≤ 1415 / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq_eps : √(1 / 10 : ℝ) ≤ 317 / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hrpow_half_add : ∀ {x : ℝ} {k : ℕ}, 0 < x →
      x ^ ((2 * (k : ℝ) + 1) / 2) = x ^ k * √x := by
    intro x k hx
    have h1 : (2 * (k : ℝ) + 1) / 2 = (k : ℝ) + (1 : ℝ) / 2 := by ring
    rw [h1, Real.rpow_add hx, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hpen_le : closedShellPenalty 3 (39 / 10) ≤
      (8 / (3 * (3.1415 : ℝ))) *
        ((2 / 5) * (2 * (100 / 117 : ℝ)) * (131 / 100) * (1 / 10 : ℝ) ^ 2 * (317 / 1000) +
          (16 / 35) * (2 : ℝ) * (1415 / 1000) * (100 / 117 : ℝ) ^ 2 * (925 / 1000) *
            (1 / 10 : ℝ) ^ 3 * (317 / 1000)) := by
    unfold closedShellPenalty
    rw [hvol_ratio, hslope]
    have h4s : (4 : ℝ) - 39 / 10 = 1 / 10 := by norm_num
    rw [h4s]
    have he1 : ((3 : ℕ) : ℝ) / 2 = (2 * ((1 : ℕ) : ℝ) + 1) / 2 := by norm_num
    have he2 : (((3 : ℕ) : ℝ) + 2) / 2 = (2 * ((2 : ℕ) : ℝ) + 1) / 2 := by norm_num
    have he3 : (((3 : ℕ) : ℝ) + 4) / 2 = (2 * ((3 : ℕ) : ℝ) + 1) / 2 := by norm_num
    rw [he1, he2, he3,
      hrpow_half_add (k := 1) (by norm_num : (0 : ℝ) < 2 * (100 / 117)),
      hrpow_half_add (k := 2) (by norm_num : (0 : ℝ) < 1 / 10),
      hrpow_half_add (k := 1) (by norm_num : (0 : ℝ) < 2),
      hrpow_half_add (k := 2) (by norm_num : (0 : ℝ) < 100 / 117),
      hrpow_half_add (k := 3) (by norm_num : (0 : ℝ) < 1 / 10)]
    have hrat_le : 8 / (3 * Real.pi) ≤ 8 / (3 * (3.1415 : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have ht1 : (2 / (((3 : ℕ) : ℝ) + 2)) * ((2 * (100 / 117 : ℝ)) ^ 1 * √(2 * (100 / 117))) *
          ((1 / 10 : ℝ) ^ 2 * √(1 / 10)) ≤
        (2 / 5) * (2 * (100 / 117 : ℝ)) * (131 / 100) * (1 / 10 : ℝ) ^ 2 * (317 / 1000) := by
      have hsub1 : (2 / (((3 : ℕ) : ℝ) + 2)) = 2 / 5 := by norm_num
      rw [hsub1, pow_one]
      nlinarith [Real.sqrt_nonneg (2 * (100 / 117 : ℝ)), Real.sqrt_nonneg (1 / 10 : ℝ),
        hsq_2K, hsq_eps]
    have ht2 : (4 * (((3 : ℕ) : ℝ) + 1) / ((((3 : ℕ) : ℝ) + 2) * (((3 : ℕ) : ℝ) + 4))) *
          ((2 : ℝ) ^ 1 * √2) * ((100 / 117 : ℝ) ^ 2 * √(100 / 117)) *
          ((1 / 10 : ℝ) ^ 3 * √(1 / 10)) ≤
        (16 / 35) * (2 : ℝ) * (1415 / 1000) * (100 / 117 : ℝ) ^ 2 * (925 / 1000) *
          (1 / 10 : ℝ) ^ 3 * (317 / 1000) := by
      have hsub2 : (4 * (((3 : ℕ) : ℝ) + 1) / ((((3 : ℕ) : ℝ) + 2) * (((3 : ℕ) : ℝ) + 4))) =
          16 / 35 := by norm_num
      rw [hsub2, pow_one]
      have hprod1 : √2 * √(100 / 117) ≤ (1415 / 1000) * (925 / 1000) :=
        mul_le_mul hsq_2 hsq_K (Real.sqrt_nonneg _) (by norm_num)
      have hprod2 : (√2 * √(100 / 117)) * √(1 / 10) ≤
          ((1415 / 1000) * (925 / 1000)) * (317 / 1000) :=
        mul_le_mul hprod1 hsq_eps (Real.sqrt_nonneg _) (by norm_num)
      nlinarith
    have hsum_nn : 0 ≤ (2 / (((3 : ℕ) : ℝ) + 2)) *
          ((2 * (100 / 117 : ℝ)) ^ 1 * √(2 * (100 / 117))) * ((1 / 10 : ℝ) ^ 2 * √(1 / 10)) +
        (4 * (((3 : ℕ) : ℝ) + 1) / ((((3 : ℕ) : ℝ) + 2) * (((3 : ℕ) : ℝ) + 4))) *
          ((2 : ℝ) ^ 1 * √2) * ((100 / 117 : ℝ) ^ 2 * √(100 / 117)) *
          ((1 / 10 : ℝ) ^ 3 * √(1 / 10)) := by positivity
    exact mul_le_mul hrat_le (add_le_add ht1 ht2) hsum_nn (by positivity)
  have hpi2 : (3.1415 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by nlinarith
  have hmain_ge :
      (1 - (24 / 2 : ℝ) *
        ((8 / (3 * (3.1415 : ℝ))) *
          ((2 / 5) * (2 * (100 / 117 : ℝ)) * (131 / 100) * (1 / 10 : ℝ) ^ 2 * (317 / 1000) +
            (16 / 35) * (2 : ℝ) * (1415 / 1000) * (100 / 117 : ℝ) ^ 2 * (925 / 1000) *
              (1 / 10 : ℝ) ^ 3 * (317 / 1000)))) *
        ((3.1415 : ℝ) ^ 2 / 2 / ((39 / 10 : ℝ) ^ 4 / 2)) ≤
      (1 - ((24 : ℕ) : ℝ) / 2 * closedShellPenalty 3 (39 / 10)) *
        (Real.pi ^ 2 / 2 / ((39 / 10 : ℝ) ^ 4 / 2)) := by
    have h1 : 1 - (24 / 2 : ℝ) *
        ((8 / (3 * (3.1415 : ℝ))) *
          ((2 / 5) * (2 * (100 / 117 : ℝ)) * (131 / 100) * (1 / 10 : ℝ) ^ 2 * (317 / 1000) +
            (16 / 35) * (2 : ℝ) * (1415 / 1000) * (100 / 117 : ℝ) ^ 2 * (925 / 1000) *
              (1 / 10 : ℝ) ^ 3 * (317 / 1000))) ≤
        1 - ((24 : ℕ) : ℝ) / 2 * closedShellPenalty 3 (39 / 10) := by
      have : ((24 : ℕ) : ℝ) / 2 = 12 := by norm_num
      linarith
    have h2 : (3.1415 : ℝ) ^ 2 / 2 / ((39 / 10 : ℝ) ^ 4 / 2) ≤
        Real.pi ^ 2 / 2 / ((39 / 10 : ℝ) ^ 4 / 2) := by
      gcongr
    refine mul_le_mul h1 h2 (by positivity) ?_
    have hpos_lhs : (0 : ℝ) ≤ 1 - (24 / 2 : ℝ) *
        ((8 / (3 * (3.1415 : ℝ))) *
          ((2 / 5) * (2 * (100 / 117 : ℝ)) * (131 / 100) * (1 / 10 : ℝ) ^ 2 * (317 / 1000) +
            (16 / 35) * (2 : ℝ) * (1415 / 1000) * (100 / 117 : ℝ) ^ 2 * (925 / 1000) *
              (1 / 10 : ℝ) ^ 3 * (317 / 1000))) := by norm_num
    linarith
  have hnum : (413 / 10000 : ℝ) ≤
      (1 - (24 / 2 : ℝ) *
        ((8 / (3 * (3.1415 : ℝ))) *
          ((2 / 5) * (2 * (100 / 117 : ℝ)) * (131 / 100) * (1 / 10 : ℝ) ^ 2 * (317 / 1000) +
            (16 / 35) * (2 : ℝ) * (1415 / 1000) * (100 / 117 : ℝ) ^ 2 * (925 / 1000) *
              (1 / 10 : ℝ) ^ 3 * (317 / 1000)))) *
        ((3.1415 : ℝ) ^ 2 / 2 / ((39 / 10 : ℝ) ^ 4 / 2)) := by
    norm_num
  exact hnum.trans hmain_ge

theorem d4_bound_lt_413_10000 : Real.pi ^ 2 / 256 < 413 / 10000 := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi0 : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- **Breaking Blichfeldt–`D₄` in `ℝ⁴`**: `π² / 256 < radoUnitBallConstant 4`. -/
theorem rado_4d_beats_d4 : Real.pi ^ 2 / 256 < radoUnitBallConstant 4 :=
  lt_of_lt_of_le d4_bound_lt_413_10000 (le_radoUnitBallConstant unitBallCoveringRatio_4_413_10000)

/-! ## 8D Viazovska `E₈` lattice (`s = 27 / 7`, kissing number `240`, bound `126 / 100000`) -/

/-- Lower-triangular integer basis map `ℤ⁸ → 2 E₈ ⊂ ℤ⁸`:
all entries have the same parity as `z 0`, and `4 ∣ ∑ i, e8Int z i`. -/
def e8Int (z : Fin 8 → ℤ) : Fin 8 → ℤ := fun i =>
  match i with
  | 0 => z 0
  | 1 => z 0 + 2 * z 1
  | 2 => z 0 + 2 * z 2
  | 3 => z 0 + 2 * z 3
  | 4 => z 0 + 2 * z 4
  | 5 => z 0 + 2 * z 5
  | 6 => z 0 + 2 * z 6
  | 7 => z 0 + 2 * (z 1 + z 2 + z 3 + z 4 + z 5 + z 6) + 4 * z 7

/-- Exact integer inverse of `e8Int` on `2 E₈`. -/
def e8Inv (y : Fin 8 → ℤ) : Fin 8 → ℤ := fun i =>
  match i with
  | 0 => y 0
  | 1 => (y 1 - y 0) / 2
  | 2 => (y 2 - y 0) / 2
  | 3 => (y 3 - y 0) / 2
  | 4 => (y 4 - y 0) / 2
  | 5 => (y 5 - y 0) / 2
  | 6 => (y 6 - y 0) / 2
  | 7 => (y 7 + 5 * y 0 - y 1 - y 2 - y 3 - y 4 - y 5 - y 6) / 4

private theorem e8Inv_e8Int (z : Fin 8 → ℤ) : e8Inv (e8Int z) = z := by
  funext i
  fin_cases i <;> simp [e8Inv, e8Int]
  omega

private theorem e8Int_e8Inv {y : Fin 8 → ℤ}
    (hpar : ∀ i : Fin 8, y i % 2 = y 0 % 2)
    (hsum : (∑ i : Fin 8, y i) % 4 = 0) :
    e8Int (e8Inv y) = y := by
  have hdiff : ∀ i : Fin 8, 2 * ((y i - y 0) / 2) = y i - y 0 := fun i => by
    have := hpar i; omega
  have h1 := hdiff 1; have h2 := hdiff 2; have h3 := hdiff 3
  have h4 := hdiff 4; have h5 := hdiff 5; have h6 := hdiff 6
  rw [Fin.sum_univ_eight] at hsum
  have hmod4 : 4 * ((y 7 + 5 * y 0 - y 1 - y 2 - y 3 - y 4 - y 5 - y 6) / 4) =
      y 7 + 5 * y 0 - y 1 - y 2 - y 3 - y 4 - y 5 - y 6 := by
    have p1 := hpar 1; have p2 := hpar 2; have p3 := hpar 3
    have p4 := hpar 4; have p5 := hpar 5; have p6 := hpar 6
    have heven6 : (y 1 + y 2 + y 3 + y 4 + y 5 + y 6) % 2 = 0 := by omega
    have hdiv4 : (y 7 + 5 * y 0 - y 1 - y 2 - y 3 - y 4 - y 5 - y 6) % 4 = 0 := by omega
    omega
  funext i
  fin_cases i
  · rfl
  · simp [e8Int, e8Inv]; linarith
  · simp [e8Int, e8Inv]; linarith
  · simp [e8Int, e8Inv]; linarith
  · simp [e8Int, e8Inv]; linarith
  · simp [e8Int, e8Inv]; linarith
  · simp [e8Int, e8Inv]; linarith
  · simp [e8Int, e8Inv]; linarith

private theorem e8Int_parity (z : Fin 8 → ℤ) (i : Fin 8) :
    e8Int z i % 2 = e8Int z 0 % 2 := by
  fin_cases i <;> simp [e8Int]
  omega

private theorem e8Int_sum_mod4 (z : Fin 8 → ℤ) :
    (∑ i : Fin 8, e8Int z i) % 4 = 0 := by
  rw [Fin.sum_univ_eight]
  simp only [e8Int]
  omega

private theorem e8Int_sum_sq_mod8 (z : Fin 8 → ℤ) :
    8 ∣ ∑ i : Fin 8, (e8Int z i) ^ 2 := by
  rw [Fin.sum_univ_eight]
  have heven_or_odd : z 0 % 2 = 0 ∨ z 0 % 2 = 1 := Int.emod_two_eq_zero_or_one (z 0)
  rcases heven_or_odd with h0 | h1
  · -- All entries are even: write `z 0 = 2 * a₀`, so `∑ yᵢ² = 4 * ∑ aᵢ²`, and `∑ aᵢ` is even.
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℤ, z 0 = 2 * a₀ := ⟨z 0 / 2, by omega⟩
    have hexp :
        e8Int z 0 ^ 2 + e8Int z 1 ^ 2 + e8Int z 2 ^ 2 + e8Int z 3 ^ 2 +
          e8Int z 4 ^ 2 + e8Int z 5 ^ 2 + e8Int z 6 ^ 2 + e8Int z 7 ^ 2 =
        4 * (a₀ ^ 2 + (a₀ + z 1) ^ 2 + (a₀ + z 2) ^ 2 + (a₀ + z 3) ^ 2 +
          (a₀ + z 4) ^ 2 + (a₀ + z 5) ^ 2 + (a₀ + z 6) ^ 2 +
          (a₀ + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + 2 * z 7) ^ 2) := by
      simp only [e8Int, ha₀]; ring
    rw [hexp]
    have hsq_mod2 : ∀ a : ℤ, a ^ 2 % 2 = a % 2 := fun a => by
      rcases Int.emod_two_eq_zero_or_one a with h | h <;> simp [pow_two, Int.mul_emod, h]
    have h2dvd : 2 ∣ (a₀ ^ 2 + (a₀ + z 1) ^ 2 + (a₀ + z 2) ^ 2 + (a₀ + z 3) ^ 2 +
          (a₀ + z 4) ^ 2 + (a₀ + z 5) ^ 2 + (a₀ + z 6) ^ 2 +
          (a₀ + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + 2 * z 7) ^ 2) := by
      apply Int.dvd_of_emod_eq_zero
      have m0 := hsq_mod2 a₀
      have m1 := hsq_mod2 (a₀ + z 1)
      have m2 := hsq_mod2 (a₀ + z 2)
      have m3 := hsq_mod2 (a₀ + z 3)
      have m4 := hsq_mod2 (a₀ + z 4)
      have m5 := hsq_mod2 (a₀ + z 5)
      have m6 := hsq_mod2 (a₀ + z 6)
      have m7 := hsq_mod2 (a₀ + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + 2 * z 7)
      omega
    rcases h2dvd with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  · -- All entries are odd: every odd square is `≡ 1 (mod 8)`, so 8 odd squares sum to `0 (mod 8)`.
    have hodd_sq : ∀ y : ℤ, y % 2 = 1 → y ^ 2 % 8 = 1 := by
      intro y hy
      obtain ⟨k, rfl⟩ : ∃ k : ℤ, y = 2 * k + 1 := ⟨y / 2, by omega⟩
      have hkk : 2 ∣ k * (k + 1) := by
        rcases Int.emod_two_eq_zero_or_one k with hk | hk
        · obtain ⟨q, hq⟩ : ∃ q : ℤ, k = 2 * q := ⟨k / 2, by omega⟩
          exact ⟨q * (2 * q + 1), by rw [hq]; ring⟩
        · obtain ⟨q, hq⟩ : ∃ q : ℤ, k = 2 * q + 1 := ⟨k / 2, by omega⟩
          exact ⟨(2 * q + 1) * (q + 1), by rw [hq]; ring⟩
      rcases hkk with ⟨m, hm⟩
      have hsq : (2 * k + 1) ^ 2 = 8 * m + 1 := by linarith
      omega
    have q0 := hodd_sq (e8Int z 0) (by simp [e8Int]; omega)
    have q1 := hodd_sq (e8Int z 1) (by rw [e8Int_parity]; simp [e8Int]; omega)
    have q2 := hodd_sq (e8Int z 2) (by rw [e8Int_parity]; simp [e8Int]; omega)
    have q3 := hodd_sq (e8Int z 3) (by rw [e8Int_parity]; simp [e8Int]; omega)
    have q4 := hodd_sq (e8Int z 4) (by rw [e8Int_parity]; simp [e8Int]; omega)
    have q5 := hodd_sq (e8Int z 5) (by rw [e8Int_parity]; simp [e8Int]; omega)
    have q6 := hodd_sq (e8Int z 6) (by rw [e8Int_parity]; simp [e8Int]; omega)
    have q7 := hodd_sq (e8Int z 7) (by rw [e8Int_parity]; simp [e8Int]; omega)
    apply Int.dvd_of_emod_eq_zero
    omega

/-- The shrunken `E₈(s)` root lattice equivalence in `ℝ⁸` with minimal nonzero length `s`
and covolume `s⁸ / 16`. -/
def e8Equiv (s : ℝ) (hs : 0 < s) :
    EuclideanSpace ℝ (Fin 8) ≃L[ℝ] EuclideanSpace ℝ (Fin 8) :=
  let c : ℝ := s / (2 * √2)
  have hc : c ≠ 0 := div_ne_zero hs.ne' (by positivity)
  let f : EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] EuclideanSpace ℝ (Fin 8) :=
    { toFun := fun x => WithLp.toLp 2 fun i : Fin 8 =>
        match i with
        | 0 => c * x.ofLp 0
        | 1 => c * (x.ofLp 0 + 2 * x.ofLp 1)
        | 2 => c * (x.ofLp 0 + 2 * x.ofLp 2)
        | 3 => c * (x.ofLp 0 + 2 * x.ofLp 3)
        | 4 => c * (x.ofLp 0 + 2 * x.ofLp 4)
        | 5 => c * (x.ofLp 0 + 2 * x.ofLp 5)
        | 6 => c * (x.ofLp 0 + 2 * x.ofLp 6)
        | 7 => c * (x.ofLp 0 + 2 * (x.ofLp 1 + x.ofLp 2 + x.ofLp 3 + x.ofLp 4 + x.ofLp 5 + x.ofLp 6) +
            4 * x.ofLp 7)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp <;> ring }
  let g : EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] EuclideanSpace ℝ (Fin 8) :=
    { toFun := fun y => WithLp.toLp 2 fun i : Fin 8 =>
        match i with
        | 0 => c⁻¹ * y.ofLp 0
        | 1 => c⁻¹ * ((y.ofLp 1 - y.ofLp 0) / 2)
        | 2 => c⁻¹ * ((y.ofLp 2 - y.ofLp 0) / 2)
        | 3 => c⁻¹ * ((y.ofLp 3 - y.ofLp 0) / 2)
        | 4 => c⁻¹ * ((y.ofLp 4 - y.ofLp 0) / 2)
        | 5 => c⁻¹ * ((y.ofLp 5 - y.ofLp 0) / 2)
        | 6 => c⁻¹ * ((y.ofLp 6 - y.ofLp 0) / 2)
        | 7 => c⁻¹ * ((y.ofLp 7 + 5 * y.ofLp 0 - y.ofLp 1 - y.ofLp 2 - y.ofLp 3 -
            y.ofLp 4 - y.ofLp 5 - y.ofLp 6) / 4)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp <;> ring }
  (LinearEquiv.ofLinearMap f g
    (LinearMap.ext fun y => by
      ext i; fin_cases i <;> simp [f, g] <;> field_simp [hc] <;> ring)
    (LinearMap.ext fun x => by
      ext i; fin_cases i <;> simp [f, g] <;> field_simp [hc] <;> ring)).toContinuousLinearEquiv

private theorem e8Equiv_intVec (s : ℝ) (hs : 0 < s) (z : Fin 8 → ℤ) (i : Fin 8) :
    (e8Equiv s hs (intVec z)).ofLp i = (s / (2 * √2)) * (e8Int z i : ℝ) := by
  fin_cases i <;> simp [e8Equiv, intVec, e8Int]

theorem norm_sq_e8Equiv_intVec (s : ℝ) (hs : 0 < s) (z : Fin 8 → ℤ) :
    ‖e8Equiv s hs (intVec z)‖ ^ 2 = (s ^ 2 / 8) * ∑ i : Fin 8, ((e8Int z i : ℝ) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsq : (2 * √2 : ℝ) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  calc
    ∑ i : Fin 8, ‖(e8Equiv s hs (intVec z)).ofLp i‖ ^ 2
        = ∑ i : Fin 8, (s / (2 * √2)) ^ 2 * (e8Int z i : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [e8Equiv_intVec, Real.norm_eq_abs, sq_abs, mul_pow]
    _ = (s ^ 2 / 8) * ∑ i : Fin 8, ((e8Int z i : ℝ) ^ 2) := by
          rw [← Finset.mul_sum, div_pow, hsq]

theorem abs_det_e8Equiv (s : ℝ) (hs : 0 < s) :
    |LinearMap.det (e8Equiv s hs :
        EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] EuclideanSpace ℝ (Fin 8))| = s ^ 8 / 16 := by
  let b := (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis
  let M : Matrix (Fin 8) (Fin 8) ℝ :=
    LinearMap.toMatrix b b (e8Equiv s hs : EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] EuclideanSpace ℝ (Fin 8))
  have hdet_eq : LinearMap.det (e8Equiv s hs :
      EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] EuclideanSpace ℝ (Fin 8)) = M.det :=
    (LinearMap.det_toMatrix b _).symm
  have hlt : M.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    dsimp only [M, b]
    rw [LinearMap.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    fin_cases i
    · have h0j : (0 : Fin 8) ≠ j := ne_of_lt hij
      simp [e8Equiv, h0j]
    · have h0j : (0 : Fin 8) ≠ j := ne_of_lt (lt_trans (by decide : (0 : Fin 8) < 1) hij)
      have h1j : (1 : Fin 8) ≠ j := ne_of_lt hij
      simp [e8Equiv, h0j, h1j]
    · have h0j : (0 : Fin 8) ≠ j := ne_of_lt (lt_trans (by decide : (0 : Fin 8) < 2) hij)
      have h2j : (2 : Fin 8) ≠ j := ne_of_lt hij
      simp [e8Equiv, h0j, h2j]
    · have h0j : (0 : Fin 8) ≠ j := ne_of_lt (lt_trans (by decide : (0 : Fin 8) < 3) hij)
      have h3j : (3 : Fin 8) ≠ j := ne_of_lt hij
      simp [e8Equiv, h0j, h3j]
    · have h0j : (0 : Fin 8) ≠ j := ne_of_lt (lt_trans (by decide : (0 : Fin 8) < 4) hij)
      have h4j : (4 : Fin 8) ≠ j := ne_of_lt hij
      simp [e8Equiv, h0j, h4j]
    · have h0j : (0 : Fin 8) ≠ j := ne_of_lt (lt_trans (by decide : (0 : Fin 8) < 5) hij)
      have h5j : (5 : Fin 8) ≠ j := ne_of_lt hij
      simp [e8Equiv, h0j, h5j]
    · have h0j : (0 : Fin 8) ≠ j := ne_of_lt (lt_trans (by decide : (0 : Fin 8) < 6) hij)
      have h6j : (6 : Fin 8) ≠ j := ne_of_lt hij
      simp [e8Equiv, h0j, h6j]
    · exact absurd hij (not_lt_of_ge (Fin.le_last j))
  have hM_det : M.det = s ^ 8 / 16 := by
    rw [Matrix.det_of_isLowerTriangular M hlt, Fin.prod_univ_eight]
    have hdiag : ∀ i : Fin 8, M i i =
        match i with
        | 0 => s / (2 * √2)
        | 1 => s / (2 * √2) * 2
        | 2 => s / (2 * √2) * 2
        | 3 => s / (2 * √2) * 2
        | 4 => s / (2 * √2) * 2
        | 5 => s / (2 * √2) * 2
        | 6 => s / (2 * √2) * 2
        | 7 => s / (2 * √2) * 4 := by
      intro i
      dsimp only [M, b]
      rw [LinearMap.toMatrix_apply]
      simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
      fin_cases i <;> simp [e8Equiv]
    rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3, hdiag 4, hdiag 5, hdiag 6, hdiag 7]
    have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpow8 : (√2 : ℝ) ^ 8 = 16 := by
      calc (√2 : ℝ) ^ 8 = ((√2 : ℝ) ^ 2) ^ 4 := by ring
        _ = 16 := by rw [hsq2]; norm_num
    have hne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
    nlinarith [hpow8]
  rw [hdet_eq, hM_det, abs_of_pos (by positivity)]

/-- Bijection from `Fin 7 → Bool` onto the `128` odd-parity roots `(±1)^8` of `2 E₈`. -/
def mkOddRoot (b : Fin 7 → Bool) : Fin 8 → ℤ := fun i =>
  if h : i.val < 7 then (if b ⟨i.val, h⟩ then 1 else -1)
  else
    let s7 : ℤ := ∑ j : Fin 7, if b j then (1 : ℤ) else -1
    if (s7 + 1) % 4 = 0 then 1 else -1

def e8OddRoots : Finset (Fin 8 → ℤ) :=
  Finset.univ.image mkOddRoot

private theorem mkOddRoot_injective : Function.Injective mkOddRoot := by
  intro b₁ b₂ heq
  funext j
  have hval := congr_fun heq ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩
  dsimp only [mkOddRoot] at hval
  simp only [j.isLt, ↓reduceDIte] at hval
  cases h1 : b₁ j <;> cases h2 : b₂ j <;> simp_all

private theorem card_e8OddRoots : e8OddRoots.card = 128 := by
  unfold e8OddRoots
  rw [Finset.card_image_of_injective _ mkOddRoot_injective, Finset.card_univ, Fintype.card_fun]
  norm_num

private theorem mkOddRoot_props (b : Fin 7 → Bool) :
    (∀ i : Fin 8, mkOddRoot b i = 1 ∨ mkOddRoot b i = -1) ∧
    (∑ i : Fin 8, mkOddRoot b i) % 4 = 0 := by
  constructor
  · intro i
    dsimp only [mkOddRoot]
    split_ifs <;> simp
  · rw [Fin.sum_univ_castSucc]
    have hlast : mkOddRoot b (Fin.last 7) =
        if ((∑ j : Fin 7, if b j then (1 : ℤ) else -1) + 1) % 4 = 0 then 1 else -1 := by
      simp [mkOddRoot, Fin.last]
    have hcast : ∀ j : Fin 7, mkOddRoot b j.castSucc = if b j then (1 : ℤ) else -1 := by
      intro j
      simp [mkOddRoot, j.isLt]
    simp_rw [hcast, hlast]
    set s7 : ℤ := ∑ j : Fin 7, if b j then (1 : ℤ) else -1
    have hs7_odd : s7 % 2 = 1 := by
      have hterm : ∀ j : Fin 7, (if b j then (1 : ℤ) else -1) % 2 = 1 := fun j => by
        cases b j <;> decide
      have h7 : s7 = (if b 0 then 1 else -1) + (if b 1 then 1 else -1) +
          (if b 2 then 1 else -1) + (if b 3 then 1 else -1) +
          (if b 4 then 1 else -1) + (if b 5 then 1 else -1) +
          (if b 6 then 1 else -1) := by
        dsimp only [s7]
        rw [Fin.sum_univ_seven]
      rw [h7]
      have t0 := hterm 0; have t1 := hterm 1; have t2 := hterm 2; have t3 := hterm 3
      have t4 := hterm 4; have t5 := hterm 5; have t6 := hterm 6
      omega
    split_ifs with h <;> omega

private theorem mem_e8OddRoots_of_pm1 {y : Fin 8 → ℤ}
    (hpm : ∀ i : Fin 8, y i = 1 ∨ y i = -1) (hsum : (∑ i : Fin 8, y i) % 4 = 0) :
    y ∈ e8OddRoots := by
  let b : Fin 7 → Bool := fun j => decide (y j.castSucc = 1)
  refine Finset.mem_image.mpr ⟨b, Finset.mem_univ b, ?_⟩
  funext i
  by_cases hi : i.val < 7
  · have hcast : (⟨i.val, hi⟩ : Fin 7).castSucc = i := Fin.ext rfl
    simp only [mkOddRoot, b, dite_eq_left hi, hcast]
    rcases hpm i with h | h <;> simp [h]
  · have hi7 : i = Fin.last 7 := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
    subst hi7
    rw [Fin.sum_univ_castSucc] at hsum
    have h7eq : (∑ j : Fin 7, if b j then (1 : ℤ) else -1) = ∑ j : Fin 7, y j.castSucc := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [b]
      rcases hpm j.castSucc with h | h <;> simp [h]
    dsimp only [mkOddRoot]
    rw [dite_eq_right (by decide : ¬ (Fin.last 7 : Fin 8).val < 7), h7eq]
    rcases hpm (Fin.last 7) with h | h <;> rw [h] at hsum ⊢
    · rw [ite_eq_left hsum]
    · rw [ite_eq_right (by omega)]

/-- The `240` roots of `2 E₈`: `112` even two-support roots plus `128` odd-parity roots. -/
def e8Roots240 : Finset (Fin 8 → ℤ) :=
  twoSupportRoots 8 2 ∪ e8OddRoots

/-- The `240` integer-basis kissing vectors of `E₈`. -/
def e8Kissing240 : Finset (Fin 8 → ℤ) :=
  e8Roots240.image e8Inv

private theorem e8Roots240_props {y : Fin 8 → ℤ} (hy : y ∈ e8Roots240) :
    (∀ i : Fin 8, y i % 2 = y 0 % 2) ∧ (∑ i : Fin 8, y i) % 4 = 0 ∧
      ∑ i : Fin 8, (y i) ^ 2 = 8 := by
  rcases Finset.mem_union.mp hy with heven | hodd
  · have hdvd2 : ∀ i : Fin 8, 2 ∣ y i := dvd_coord_of_mem_twoSupportRoots heven
    have hpar : ∀ i : Fin 8, y i % 2 = y 0 % 2 := fun i => by
      rw [Int.emod_eq_zero_of_dvd (hdvd2 i), Int.emod_eq_zero_of_dvd (hdvd2 0)]
    have hsum4 : (∑ i : Fin 8, y i) % 4 = 0 := by
      have hd := sum_dvd_of_mem_twoSupportRoots heven
      exact Int.emod_eq_zero_of_dvd (by simpa using hd)
    have hsq : ∑ i : Fin 8, (y i) ^ 2 = 8 := by
      simpa using sum_sq_of_mem_twoSupportRoots heven
    exact ⟨hpar, hsum4, hsq⟩
  · rcases Finset.mem_image.mp hodd with ⟨b, _, rfl⟩
    obtain ⟨hpm, hsum4⟩ := mkOddRoot_props b
    have hpar : ∀ i : Fin 8, mkOddRoot b i % 2 = mkOddRoot b 0 % 2 := fun i => by
      rcases hpm i with hi | hi <;> rcases hpm 0 with h0 | h0 <;> simp [hi, h0]
    have hsq : ∑ i : Fin 8, (mkOddRoot b i) ^ 2 = 8 := by
      have h1 : ∀ i : Fin 8, (mkOddRoot b i) ^ 2 = 1 := fun i => by
        rcases hpm i with h | h <;> simp [h]
      simp [h1]
    exact ⟨hpar, hsum4, hsq⟩

theorem card_e8Kissing240 : e8Kissing240.card = 240 := by
  unfold e8Kissing240
  have hinj : Set.InjOn e8Inv (e8Roots240 : Set (Fin 8 → ℤ)) := by
    intro y₁ hy₁ y₂ hy₂ heq
    obtain ⟨hp₁, hs₁, _⟩ := e8Roots240_props hy₁
    obtain ⟨hp₂, hs₂, _⟩ := e8Roots240_props hy₂
    rw [← e8Int_e8Inv hp₁ hs₁, ← e8Int_e8Inv hp₂ hs₂, heq]
  have hdisj : Disjoint (twoSupportRoots 8 2) e8OddRoots := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    have h0_even : y 0 % 2 = 0 := Int.emod_eq_zero_of_dvd (dvd_coord_of_mem_twoSupportRoots h1 0)
    rcases Finset.mem_image.mp h2 with ⟨b, _, rfl⟩
    rcases (mkOddRoot_props b).1 0 with h | h <;> omega
  rw [Finset.card_image_of_injOn hinj, e8Roots240, Finset.card_union_of_disjoint hdisj,
    card_twoSupportRoots (by decide : (2 : ℤ) ≠ 0), card_e8OddRoots]
  have hpairs : (orderedPairs 8).card = 28 := by decide
  rw [hpairs]

theorem norm_e8Equiv_kissing240 (s : ℝ) (hs : 0 < s) {u : Fin 8 → ℤ} (hu : u ∈ e8Kissing240) :
    ‖e8Equiv s hs (intVec u)‖ = s := by
  rcases Finset.mem_image.mp hu with ⟨y, hy, rfl⟩
  obtain ⟨hpar, hsum4, hsq_int⟩ := e8Roots240_props hy
  have hsq_real : ∑ i : Fin 8, ((e8Int (e8Inv y) i : ℝ) ^ 2) = 8 := by
    rw [e8Int_e8Inv hpar hsum4]
    exact_mod_cast hsq_int
  have hnsq : ‖e8Equiv s hs (intVec (e8Inv y))‖ ^ 2 = s ^ 2 := by
    rw [norm_sq_e8Equiv_intVec s hs, hsq_real]
    ring
  nlinarith [norm_nonneg (e8Equiv s hs (intVec (e8Inv y))), hs]

theorem e8_close_step_mem_kissing240 {s : ℝ} (hs3 : 3 < s) {z : Fin 8 → ℤ}
    (hz : z ≠ 0) (hle : ‖e8Equiv s (by linarith) (intVec z)‖ ≤ 4) :
    z ∈ e8Kissing240 := by
  have hs : 0 < s := by linarith
  have hsq_le : ‖e8Equiv s hs (intVec z)‖ ^ 2 ≤ 16 := by
    nlinarith [norm_nonneg (e8Equiv s hs (intVec z))]
  rw [norm_sq_e8Equiv_intVec s hs] at hsq_le
  set S : ℤ := ∑ i : Fin 8, (e8Int z i) ^ 2
  have hS_real : (S : ℝ) = ∑ i : Fin 8, ((e8Int z i : ℝ) ^ 2) := by
    dsimp only [S]; push_cast; rfl
  rw [← hS_real] at hsq_le
  have hS_pos : 0 < S := by
    have hnn : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
    refine lt_of_le_of_ne hnn ?_
    intro h0
    apply hz
    have hy0 : e8Int z = 0 := by
      funext i
      have hi_le : (e8Int z i) ^ 2 ≤ S :=
        Finset.single_le_sum (fun j _ => sq_nonneg (e8Int z j)) (Finset.mem_univ i)
      have hi_nn : 0 ≤ (e8Int z i) ^ 2 := sq_nonneg (e8Int z i)
      have hi0 : (e8Int z i) ^ 2 = 0 := by omega
      exact sq_eq_zero_iff.mp hi0
    have := congr_arg e8Inv hy0
    rw [e8Inv_e8Int] at this
    rw [this]
    funext i; fin_cases i <;> simp [e8Inv]
  have hS_lt16 : S < 16 := by
    by_contra hge
    push Not at hge
    have hge_r : (16 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hge
    nlinarith
  have hS_mod8 : 8 ∣ S := e8Int_sum_sq_mod8 z
  have hS_eq8 : S = 8 := by
    rcases hS_mod8 with ⟨k, hk⟩
    omega
  have hy_mem : e8Int z ∈ e8Roots240 := by
    rcases Int.emod_two_eq_zero_or_one (e8Int z 0) with h0 | h1
    · refine Finset.mem_union_left _ ?_
      refine mem_twoSupportRoots_of_sum_sq (by decide : (0 : ℤ) < 2) ?_ (by simpa [S] using hS_eq8)
      intro i
      exact Int.dvd_of_emod_eq_zero (by rw [e8Int_parity, h0])
    · refine Finset.mem_union_right _ ?_
      refine mem_e8OddRoots_of_pm1 ?_ (e8Int_sum_mod4 z)
      intro i
      have hi_odd : e8Int z i % 2 = 1 := by rw [e8Int_parity, h1]
      have hge1 : ∀ j : Fin 8, 1 ≤ (e8Int z j) ^ 2 := fun j => by
        have hj : e8Int z j % 2 = 1 := by rw [e8Int_parity, h1]
        have hpos_or_neg : 1 ≤ e8Int z j ∨ e8Int z j ≤ -1 := by omega
        rcases hpos_or_neg with h | h <;> nlinarith
      have hother : 7 ≤ ∑ j ∈ Finset.univ.erase i, (e8Int z j) ^ 2 := by
        have hsum_ge : ∑ _j ∈ Finset.univ.erase i, (1 : ℤ) ≤
            ∑ j ∈ Finset.univ.erase i, (e8Int z j) ^ 2 :=
          Finset.sum_le_sum fun j _ => hge1 j
        have hcard : (Finset.univ.erase i : Finset (Fin 8)).card = 7 := by simp
        simp only [Finset.sum_const, hcard] at hsum_ge
        exact hsum_ge
      have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin 8 => (e8Int z j) ^ 2)
        (Finset.mem_univ i)
      have hsq1 : (e8Int z i) ^ 2 = 1 := by
        have h1i := hge1 i
        dsimp only [S] at hS_eq8
        omega
      exact sq_eq_one_iff.mp hsq1
  exact Finset.mem_image.mpr ⟨e8Int z, hy_mem, e8Inv_e8Int z⟩

/-- **Explicit 8D `E₈` Record (`126 / 100000 = 0.00126`, `+27.16%` over Blichfeldt–`E₈`)**:
every finite collection of closed unit balls in `ℝ⁸` contains a pairwise-disjoint subcollection
covering at least `126 / 100000` of the total union volume. -/
theorem unitBallCoveringRatio_8_126_100000 : UnitBallCoveringRatio 8 (126 / 100000) := by
  have hs3 : (3 : ℝ) < 27 / 7 := by norm_num
  have hs4 : (27 / 7 : ℝ) < 4 := by norm_num
  have hs0 : (0 : ℝ) < 27 / 7 := by norm_num
  have hcov := unitBallCoveringRatio_of_shrunkenLattice (d := 7)
    (e8Equiv (27 / 7) hs0) hs3 hs4 e8Kissing240
    (fun z hz hle => e8_close_step_mem_kissing240 hs3 hz hle)
    (fun u hu => norm_e8Equiv_kissing240 (27 / 7) hs0 hu)
  refine unitBallCoveringRatio_mono ?_ hcov
  rw [card_e8Kissing240, abs_det_e8Equiv (27 / 7) hs0, unitBallVol_8]
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hvol_ratio : unitBallVol 7 / unitBallVol 8 = 128 / (35 * Real.pi) := by
    rw [unitBallVol_7, unitBallVol_8]
    field_simp [hpi_pos.ne']
    ring
  have hslope : capSlope (27 / 7 : ℝ) = 49 / 54 := by unfold capSlope; norm_num
  have hsq_2K : √(2 * (49 / 54 : ℝ)) ≤ 1348 / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq_K : √(49 / 54 : ℝ) ≤ 953 / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq_2 : √(2 : ℝ) ≤ 1415 / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq_eps : √(1 / 7 : ℝ) ≤ 378 / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hrpow_half_add : ∀ {x : ℝ} {k : ℕ}, 0 < x →
      x ^ ((2 * (k : ℝ) + 1) / 2) = x ^ k * √x := by
    intro x k hx
    have h1 : (2 * (k : ℝ) + 1) / 2 = (k : ℝ) + (1 : ℝ) / 2 := by ring
    rw [h1, Real.rpow_add hx, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hpen_le : closedShellPenalty 7 (27 / 7) ≤
      (128 / (35 * (3.1415 : ℝ))) *
        ((2 / 9) * (2 * (49 / 54 : ℝ)) ^ 3 * (1348 / 1000) * (1 / 7 : ℝ) ^ 4 * (378 / 1000) +
          (32 / 99) * (2 : ℝ) ^ 3 * (1415 / 1000) * (49 / 54 : ℝ) ^ 4 * (953 / 1000) *
            (1 / 7 : ℝ) ^ 5 * (378 / 1000)) := by
    unfold closedShellPenalty
    rw [hvol_ratio, hslope]
    have h4s : (4 : ℝ) - 27 / 7 = 1 / 7 := by norm_num
    rw [h4s]
    have he1 : ((7 : ℕ) : ℝ) / 2 = (2 * ((3 : ℕ) : ℝ) + 1) / 2 := by norm_num
    have he2 : (((7 : ℕ) : ℝ) + 2) / 2 = (2 * ((4 : ℕ) : ℝ) + 1) / 2 := by norm_num
    have he3 : (((7 : ℕ) : ℝ) + 4) / 2 = (2 * ((5 : ℕ) : ℝ) + 1) / 2 := by norm_num
    rw [he1, he2, he3,
      hrpow_half_add (k := 3) (by norm_num : (0 : ℝ) < 2 * (49 / 54)),
      hrpow_half_add (k := 4) (by norm_num : (0 : ℝ) < 1 / 7),
      hrpow_half_add (k := 3) (by norm_num : (0 : ℝ) < 2),
      hrpow_half_add (k := 4) (by norm_num : (0 : ℝ) < 49 / 54),
      hrpow_half_add (k := 5) (by norm_num : (0 : ℝ) < 1 / 7)]
    have hrat_le : 128 / (35 * Real.pi) ≤ 128 / (35 * (3.1415 : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have ht1 : (2 / (((7 : ℕ) : ℝ) + 2)) * ((2 * (49 / 54 : ℝ)) ^ 3 * √(2 * (49 / 54))) *
          ((1 / 7 : ℝ) ^ 4 * √(1 / 7)) ≤
        (2 / 9) * (2 * (49 / 54 : ℝ)) ^ 3 * (1348 / 1000) * (1 / 7 : ℝ) ^ 4 * (378 / 1000) := by
      have hsub1 : (2 / (((7 : ℕ) : ℝ) + 2)) = 2 / 9 := by norm_num
      rw [hsub1]
      nlinarith [Real.sqrt_nonneg (2 * (49 / 54 : ℝ)), Real.sqrt_nonneg (1 / 7 : ℝ),
        hsq_2K, hsq_eps]
    have ht2 : (4 * (((7 : ℕ) : ℝ) + 1) / ((((7 : ℕ) : ℝ) + 2) * (((7 : ℕ) : ℝ) + 4))) *
          ((2 : ℝ) ^ 3 * √2) * ((49 / 54 : ℝ) ^ 4 * √(49 / 54)) *
          ((1 / 7 : ℝ) ^ 5 * √(1 / 7)) ≤
        (32 / 99) * (2 : ℝ) ^ 3 * (1415 / 1000) * (49 / 54 : ℝ) ^ 4 * (953 / 1000) *
          (1 / 7 : ℝ) ^ 5 * (378 / 1000) := by
      have hsub2 : (4 * (((7 : ℕ) : ℝ) + 1) / ((((7 : ℕ) : ℝ) + 2) * (((7 : ℕ) : ℝ) + 4))) =
          32 / 99 := by norm_num
      rw [hsub2]
      have hprod1 : √2 * √(49 / 54) ≤ (1415 / 1000) * (953 / 1000) :=
        mul_le_mul hsq_2 hsq_K (Real.sqrt_nonneg _) (by norm_num)
      have hprod2 : (√2 * √(49 / 54)) * √(1 / 7) ≤
          ((1415 / 1000) * (953 / 1000)) * (378 / 1000) :=
        mul_le_mul hprod1 hsq_eps (Real.sqrt_nonneg _) (by norm_num)
      nlinarith
    have hsum_nn : 0 ≤ (2 / (((7 : ℕ) : ℝ) + 2)) *
          ((2 * (49 / 54 : ℝ)) ^ 3 * √(2 * (49 / 54))) * ((1 / 7 : ℝ) ^ 4 * √(1 / 7)) +
        (4 * (((7 : ℕ) : ℝ) + 1) / ((((7 : ℕ) : ℝ) + 2) * (((7 : ℕ) : ℝ) + 4))) *
          ((2 : ℝ) ^ 3 * √2) * ((49 / 54 : ℝ) ^ 4 * √(49 / 54)) *
          ((1 / 7 : ℝ) ^ 5 * √(1 / 7)) := by positivity
    exact mul_le_mul hrat_le (add_le_add ht1 ht2) hsum_nn (by positivity)
  have hpi4 : (3.1415 : ℝ) ^ 4 ≤ Real.pi ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hpi_lo.le 4
  have hmain_ge :
      (1 - (240 / 2 : ℝ) *
        ((128 / (35 * (3.1415 : ℝ))) *
          ((2 / 9) * (2 * (49 / 54 : ℝ)) ^ 3 * (1348 / 1000) * (1 / 7 : ℝ) ^ 4 * (378 / 1000) +
            (32 / 99) * (2 : ℝ) ^ 3 * (1415 / 1000) * (49 / 54 : ℝ) ^ 4 * (953 / 1000) *
              (1 / 7 : ℝ) ^ 5 * (378 / 1000)))) *
        ((3.1415 : ℝ) ^ 4 / 24 / ((27 / 7 : ℝ) ^ 8 / 16)) ≤
      (1 - ((240 : ℕ) : ℝ) / 2 * closedShellPenalty 7 (27 / 7)) *
        (Real.pi ^ 4 / 24 / ((27 / 7 : ℝ) ^ 8 / 16)) := by
    have h1 : 1 - (240 / 2 : ℝ) *
        ((128 / (35 * (3.1415 : ℝ))) *
          ((2 / 9) * (2 * (49 / 54 : ℝ)) ^ 3 * (1348 / 1000) * (1 / 7 : ℝ) ^ 4 * (378 / 1000) +
            (32 / 99) * (2 : ℝ) ^ 3 * (1415 / 1000) * (49 / 54 : ℝ) ^ 4 * (953 / 1000) *
              (1 / 7 : ℝ) ^ 5 * (378 / 1000))) ≤
        1 - ((240 : ℕ) : ℝ) / 2 * closedShellPenalty 7 (27 / 7) := by
      have : ((240 : ℕ) : ℝ) / 2 = 120 := by norm_num
      linarith
    have h2 : (3.1415 : ℝ) ^ 4 / 24 / ((27 / 7 : ℝ) ^ 8 / 16) ≤
        Real.pi ^ 4 / 24 / ((27 / 7 : ℝ) ^ 8 / 16) := by
      gcongr
    refine mul_le_mul h1 h2 (by positivity) ?_
    have hpos_lhs : (0 : ℝ) ≤ 1 - (240 / 2 : ℝ) *
        ((128 / (35 * (3.1415 : ℝ))) *
          ((2 / 9) * (2 * (49 / 54 : ℝ)) ^ 3 * (1348 / 1000) * (1 / 7 : ℝ) ^ 4 * (378 / 1000) +
            (32 / 99) * (2 : ℝ) ^ 3 * (1415 / 1000) * (49 / 54 : ℝ) ^ 4 * (953 / 1000) *
              (1 / 7 : ℝ) ^ 5 * (378 / 1000))) := by norm_num
    linarith
  have hnum : (126 / 100000 : ℝ) ≤
      (1 - (240 / 2 : ℝ) *
        ((128 / (35 * (3.1415 : ℝ))) *
          ((2 / 9) * (2 * (49 / 54 : ℝ)) ^ 3 * (1348 / 1000) * (1 / 7 : ℝ) ^ 4 * (378 / 1000) +
            (32 / 99) * (2 : ℝ) ^ 3 * (1415 / 1000) * (49 / 54 : ℝ) ^ 4 * (953 / 1000) *
              (1 / 7 : ℝ) ^ 5 * (378 / 1000)))) *
        ((3.1415 : ℝ) ^ 4 / 24 / ((27 / 7 : ℝ) ^ 8 / 16)) := by
    norm_num
  exact hnum.trans hmain_ge

theorem e8_bound_lt_126_100000 : Real.pi ^ 4 / 98304 < 126 / 100000 := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi4 : Real.pi ^ 4 < (3.1416 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hpi Real.pi_pos.le (by norm_num)
  linarith [show (3.1416 : ℝ) ^ 4 / 98304 < 126 / 100000 by norm_num]

/-- **Breaking Blichfeldt–`E₈` in `ℝ⁸`**: `π⁴ / 98304 < radoUnitBallConstant 8`. -/
theorem rado_8d_beats_e8 : Real.pi ^ 4 / 98304 < radoUnitBallConstant 8 :=
  lt_of_lt_of_le e8_bound_lt_126_100000 (le_radoUnitBallConstant unitBallCoveringRatio_8_126_100000)

end TruthMines.Results.RadoLatticeCovering
