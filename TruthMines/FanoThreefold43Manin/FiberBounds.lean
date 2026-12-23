module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TruthMines.FanoThreefold43Manin.PeyreConstant
public import TruthMines.FanoThreefold43Manin.ThinFibers
/-!
# Torsor Conic Fiber Bounds, Non-Square Small-`z` Slab, and Zariski-Closed Complement Bounds
This module develops the quantitative torsor fiber upper bounds on `openTriplesFinset B` required
both for the Zariski-open Peyre-excess theorem (`fano43_zariski_open_peyre_excess`) and for the
error-term shavings in the quantitative thin-set Manin–Peyre asymptotic
(`fano43_thin_manin_peyre_error`):
1. **Bézout norm inequalities and `SL₂(ℤ)` partner decomposition**:
   - `sQuad_div_gcd_mul_sq_maxNorm2_right_le`, `sq_maxNorm2_right_le_two_chartHeightNat`,
     `sq_maxNorm2_left_le_two_chartHeightNat`;
   - Constructive `bezoutPartner x` (`F1Int x (bezoutPartner x) = 1`,
     `MaxNorm2 (bezoutPartner x) ≤ MaxNorm2 x`) and linear coordinate decomposition
     `y = q • v + p • x` (`q = F1Int x y`, `p = F1Int y v`).
2. **Universal `2D` primitive sublattice rectangle bound (`card_prim_sublattice_rect_le`)**:
   Every additive subgroup `L ⊆ ℤ × ℤ` whose skew-determinants `F1Int u w` are all divisible by
   `e ≥ 1` contains at most `(12 * W₁ * W₂) / e + 2` primitive lattice points in
   `[-W₁, W₁] × [-W₂, W₂]`.
3. **Folded dyadic conic fiber bound (`card_y_fiber_folded_div_le`, `card_y_fiber_folded_le`)**:
   Summing the three regimes `Y₀² ≤ e B / (4 X² Z²)`, `e B / (4 X² Z²) < Y₀² ≤ e B / (S Z)`, and
   `Y₀² > e B / (S Z)` removes all spurious `log B` factors on generic fibers `(x, z)`.
-/
open Finset Filter
open scoped Topology Classical
@[expose] public noncomputable section
namespace TruthMines.FanoThreefold43Manin

/-! ### Section 1: Bézout Norm Inequalities and `SL₂(ℤ)` Partner Coordinates -/

lemma maxNorm2_right_mul_sQuad_le (x y z : ℤ × ℤ) :
    MaxNorm2 y * (sQuad z x).natAbs ≤
      2 * MaxNorm2 x * max ((F1Int x y).natAbs * MaxNorm2 z) (F2Int x y z).natAbs := by
  set M := max ((F1Int x y).natAbs * MaxNorm2 z) (F2Int x y z).natAbs
  have hM1 : (F1Int x y).natAbs * MaxNorm2 z ≤ M := le_max_left _ _
  have hM2 : (F2Int x y z).natAbs ≤ M := le_max_right _ _
  have hx1 : x.1.natAbs ≤ MaxNorm2 x := le_max_left _ _
  have hx2 : x.2.natAbs ≤ MaxNorm2 x := le_max_right _ _
  have hz1 : z.1.natAbs ≤ MaxNorm2 z := le_max_left _ _
  have hz2 : z.2.natAbs ≤ MaxNorm2 z := le_max_right _ _
  have hy1 : y.1.natAbs * (sQuad z x).natAbs ≤ 2 * MaxNorm2 x * M := by
    have heq := congrArg Int.natAbs (bezout_elim_y1 x y z).symm
    rw [Int.natAbs_mul] at heq
    calc y.1.natAbs * (sQuad z x).natAbs
        ≤ (x.1 * F2Int x y z).natAbs + (z.1 * x.2 * F1Int x y).natAbs := by
          rw [heq]; exact Int.natAbs_add_le _ _
      _ = x.1.natAbs * (F2Int x y z).natAbs +
            x.2.natAbs * ((F1Int x y).natAbs * z.1.natAbs) := by
          simp only [Int.natAbs_mul]; ring
      _ ≤ MaxNorm2 x * M + MaxNorm2 x * M :=
          Nat.add_le_add (Nat.mul_le_mul hx1 hM2)
            (Nat.mul_le_mul hx2 ((Nat.mul_le_mul_left _ hz1).trans hM1))
      _ = 2 * MaxNorm2 x * M := by ring
  have hy2 : y.2.natAbs * (sQuad z x).natAbs ≤ 2 * MaxNorm2 x * M := by
    have heq := congrArg Int.natAbs (bezout_elim_y2 x y z).symm
    rw [Int.natAbs_mul] at heq
    calc y.2.natAbs * (sQuad z x).natAbs
        ≤ (x.2 * F2Int x y z).natAbs + (z.2 * x.1 * F1Int x y).natAbs := by
          rw [heq]; exact Int.natAbs_add_le _ _
      _ = x.2.natAbs * (F2Int x y z).natAbs +
            x.1.natAbs * ((F1Int x y).natAbs * z.2.natAbs) := by
          simp only [Int.natAbs_mul]; ring
      _ ≤ MaxNorm2 x * M + MaxNorm2 x * M :=
          Nat.add_le_add (Nat.mul_le_mul hx2 hM2)
            (Nat.mul_le_mul hx1 ((Nat.mul_le_mul_left _ hz2).trans hM1))
      _ = 2 * MaxNorm2 x * M := by ring
  unfold MaxNorm2
  rcases max_choice y.1.natAbs y.2.natAbs with h | h <;> rw [h]
  · exact hy1
  · exact hy2

/-- **Sharpened Right Bézout Norm Inequality**:
When `Int.gcd x₀ x₁ = 1`, `Int.gcd y₀ y₁ = 1`, and `F₁(x, y) ≠ 0`,
`(|sQuad z x| / gcd(F₁, F₂)) · ‖y‖_∞² · ‖z‖_∞ ≤ 2 · chartHeightNat x y z`. -/

theorem sQuad_div_gcd_mul_sq_maxNorm2_right_le {x y z : ℤ × ℤ}
    (hx : Int.gcd x.1 x.2 = 1) (hy : Int.gcd y.1 y.2 = 1) (hF1 : F1Int x y ≠ 0) :
    ((sQuad z x).natAbs / Int.gcd (F1Int x y) (F2Int x y z)) *
        (MaxNorm2 y) ^ 2 * MaxNorm2 z ≤ 2 * chartHeightNat x y z := by
  set e := Int.gcd (F1Int x y) (F2Int x y z)
  have he_pos : 0 < e := Nat.pos_of_ne_zero fun h0 =>
    hF1 (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h0).1)
  have he_dvd_s : e ∣ (sQuad z x).natAbs := by
    have hgcd := gcd_F1Int_F2Int_eq_sQuad_left (z := z) hx hy
    change e = Int.gcd (F1Int x y) (sQuad z x) at hgcd
    rw [hgcd]
    exact Nat.gcd_dvd_right _ _
  have hnum_eq :
      e * chartHeightNat x y z =
        MaxNorm2 x * MaxNorm2 y * MaxNorm2 z *
          max ((F1Int x y).natAbs * MaxNorm2 z) (F2Int x y z).natAbs :=
    Nat.mul_div_cancel' (gcd_F1Int_F2Int_dvd_chartHeightNumer x y z)
  have hmul :
      e * (((sQuad z x).natAbs / e) * (MaxNorm2 y) ^ 2 * MaxNorm2 z) ≤
        e * (2 * chartHeightNat x y z) := by
    calc e * (((sQuad z x).natAbs / e) * (MaxNorm2 y) ^ 2 * MaxNorm2 z)
        = (e * ((sQuad z x).natAbs / e)) * (MaxNorm2 y) ^ 2 * MaxNorm2 z := by ring
      _ = (sQuad z x).natAbs * (MaxNorm2 y) ^ 2 * MaxNorm2 z := by
          rw [Nat.mul_div_cancel' he_dvd_s]
      _ = (MaxNorm2 y * (sQuad z x).natAbs) * (MaxNorm2 y * MaxNorm2 z) := by ring
      _ ≤ (2 * MaxNorm2 x * max ((F1Int x y).natAbs * MaxNorm2 z) (F2Int x y z).natAbs) *
            (MaxNorm2 y * MaxNorm2 z) :=
          Nat.mul_le_mul_right _ (maxNorm2_right_mul_sQuad_le x y z)
      _ = 2 * (MaxNorm2 x * MaxNorm2 y * MaxNorm2 z *
            max ((F1Int x y).natAbs * MaxNorm2 z) (F2Int x y z).natAbs) := by ring
      _ = e * (2 * chartHeightNat x y z) := by rw [← hnum_eq]; ring
  exact Nat.le_of_mul_le_mul_left hmul he_pos

theorem sq_maxNorm2_right_le_two_chartHeightNat {x y z : ℤ × ℤ}
    (hx : Int.gcd x.1 x.2 = 1) (hy : Int.gcd y.1 y.2 = 1)
    (hF1 : F1Int x y ≠ 0) (hsx : sQuad z x ≠ 0) :
    (MaxNorm2 y) ^ 2 * MaxNorm2 z ≤ 2 * chartHeightNat x y z := by
  set e := Int.gcd (F1Int x y) (F2Int x y z)
  have he_pos : 0 < e := Nat.pos_of_ne_zero fun h0 =>
    hF1 (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h0).1)
  have he_dvd_s : e ∣ (sQuad z x).natAbs := by
    have hgcd := gcd_F1Int_F2Int_eq_sQuad_left (z := z) hx hy
    change e = Int.gcd (F1Int x y) (sQuad z x) at hgcd
    rw [hgcd]
    exact Nat.gcd_dvd_right _ _
  have hs_pos : 0 < (sQuad z x).natAbs := Int.natAbs_pos.mpr hsx
  have hdiv_pos : 1 ≤ (sQuad z x).natAbs / e :=
    Nat.div_pos (Nat.le_of_dvd hs_pos he_dvd_s) he_pos
  calc (MaxNorm2 y) ^ 2 * MaxNorm2 z
      = 1 * (MaxNorm2 y) ^ 2 * MaxNorm2 z := by ring
    _ ≤ ((sQuad z x).natAbs / e) * (MaxNorm2 y) ^ 2 * MaxNorm2 z :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdiv_pos)
    _ ≤ 2 * chartHeightNat x y z :=
        sQuad_div_gcd_mul_sq_maxNorm2_right_le hx hy hF1

theorem sq_maxNorm2_left_le_two_chartHeightNat {x y z : ℤ × ℤ}
    (hx : Int.gcd x.1 x.2 = 1) (hy : Int.gcd y.1 y.2 = 1)
    (hF1 : F1Int x y ≠ 0) (hsy : sQuad z y ≠ 0) :
    (MaxNorm2 x) ^ 2 * MaxNorm2 z ≤ 2 * chartHeightNat x y z := by
  have hF1' : F1Int y x ≠ 0 := by
    rw [F1Int_swap]; exact neg_ne_zero.mpr hF1
  rw [← chartHeightNat_swap]
  exact sq_maxNorm2_right_le_two_chartHeightNat hy hx hF1' hsy

/-- Unreduced Bézout vector `(-gcdB x₀ x₁, gcdA x₀ x₁)`. -/

def bezoutRaw (x : ℤ × ℤ) : ℤ × ℤ :=
  (-Int.gcdB x.1 x.2, Int.gcdA x.1 x.2)

/-- Integer shift reducing `bezoutRaw x` modulo the dominant coordinate of `x`. -/

def bezoutShift (x : ℤ × ℤ) : ℤ :=
  let v₀ := bezoutRaw x
  if x = (0, 0) then 0
  else if x.2.natAbs ≤ x.1.natAbs then
    let m : ℤ := (x.1.natAbs : ℤ)
    if 0 ≤ x.1 then -(v₀.1 / m) else v₀.1 / m
  else
    let m : ℤ := (x.2.natAbs : ℤ)
    if 0 ≤ x.2 then -(v₀.2 / m) else v₀.2 / m

/-- Canonical reduced `SL₂(ℤ)` partner `v = bezoutPartner x` satisfying `F1Int x v = 1` and
`MaxNorm2 v ≤ MaxNorm2 x` for every primitive `x ∈ ℤ × ℤ`. -/

def bezoutPartner (x : ℤ × ℤ) : ℤ × ℤ :=
  let v₀ := bezoutRaw x
  let t := bezoutShift x
  (v₀.1 + t * x.1, v₀.2 + t * x.2)

theorem F1Int_bezoutPartner {x : ℤ × ℤ} (hx : Int.gcd x.1 x.2 = 1) :
    F1Int x (bezoutPartner x) = 1 := by
  have hbez : (Int.gcd x.1 x.2 : ℤ) = x.1 * Int.gcdA x.1 x.2 + x.2 * Int.gcdB x.1 x.2 :=
    Int.gcd_eq_gcd_ab x.1 x.2
  rw [hx, Nat.cast_one] at hbez
  unfold bezoutPartner bezoutRaw F1Int
  linear_combination -hbez

theorem maxNorm2_bezoutPartner_le {x : ℤ × ℤ} (hx : Int.gcd x.1 x.2 = 1) :
    MaxNorm2 (bezoutPartner x) ≤ MaxNorm2 x := by
  have hx_ne : x ≠ (0, 0) := by
    rintro rfl; simp at hx
  have hdet : F1Int x (bezoutPartner x) = 1 := F1Int_bezoutPartner hx
  set v := bezoutPartner x
  by_cases hdom : x.2.natAbs ≤ x.1.natAbs
  · have hx1_pos : 1 ≤ x.1.natAbs := by
      by_contra h0
      have hx10 : x.1.natAbs = 0 := by omega
      have hx20 : x.2.natAbs = 0 := by omega
      exact hx_ne (Prod.ext (Int.natAbs_eq_zero.mp hx10) (Int.natAbs_eq_zero.mp hx20))
    have hmax_x : MaxNorm2 x = x.1.natAbs := max_eq_left hdom
    set m : ℤ := (x.1.natAbs : ℤ)
    have hm_pos : 0 < m := Int.natCast_pos.mpr hx1_pos
    have hv1_eq : v.1 = (bezoutRaw x).1 % m := by
      dsimp [v, bezoutPartner, bezoutShift]
      simp only [hx_ne, ↓reduceIte, hdom]
      have hdiv := Int.mul_ediv_add_emod (bezoutRaw x).1 m
      by_cases hsign : 0 ≤ x.1
      · simp only [hsign, ↓reduceIte]
        have hxm : x.1 = m := by dsimp [m]; omega
        rw [hxm]; simp only [m, Int.natAbs_natCast]; linarith
      · simp only [hsign, ↓reduceIte]
        have hxm : x.1 = -m := by dsimp [m]; omega
        rw [hxm]; simp only [m, Int.natAbs_neg, Int.natAbs_natCast]; linarith
    have hv1_nn : 0 ≤ v.1 := by rw [hv1_eq]; exact Int.emod_nonneg _ hm_pos.ne'
    have hv1_lt : v.1 < m := by rw [hv1_eq]; exact Int.emod_lt_of_pos _ hm_pos
    have hv1_abs : v.1.natAbs ≤ x.1.natAbs - 1 := by
      have : (v.1.natAbs : ℤ) < (x.1.natAbs : ℤ) := by
        rwa [Int.natAbs_of_nonneg hv1_nn]
      have hlt_nat : v.1.natAbs < x.1.natAbs := Int.ofNat_lt.mp this
      omega
    have hv2_mul : x.1.natAbs * v.2.natAbs ≤ x.1.natAbs * x.1.natAbs := by
      have hid : x.1 * v.2 = 1 + x.2 * v.1 := by
        unfold F1Int at hdet; linarith
      have habs := congrArg Int.natAbs hid
      rw [Int.natAbs_mul] at habs
      calc x.1.natAbs * v.2.natAbs
          ≤ (1 : ℤ).natAbs + (x.2 * v.1).natAbs := by
            rw [habs]; exact Int.natAbs_add_le _ _
        _ = 1 + x.2.natAbs * v.1.natAbs := by simp [Int.natAbs_mul]
        _ ≤ 1 + x.1.natAbs * (x.1.natAbs - 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul hdom hv1_abs) 1
        _ ≤ x.1.natAbs * x.1.natAbs := by
            obtain ⟨k, hk⟩ : ∃ k, x.1.natAbs = k + 1 := ⟨x.1.natAbs - 1, by omega⟩
            rw [hk]; simp only [Nat.add_sub_cancel]; nlinarith
    have hv2_abs : v.2.natAbs ≤ x.1.natAbs := Nat.le_of_mul_le_mul_left hv2_mul hx1_pos
    rw [hmax_x]
    exact max_le (hv1_abs.trans (Nat.sub_le _ _)) hv2_abs
  · push Not at hdom
    have hx2_pos : 1 ≤ x.2.natAbs := by omega
    have hmax_x : MaxNorm2 x = x.2.natAbs := max_eq_right hdom.le
    set m : ℤ := (x.2.natAbs : ℤ)
    have hm_pos : 0 < m := Int.natCast_pos.mpr hx2_pos
    have hv2_eq : v.2 = (bezoutRaw x).2 % m := by
      dsimp [v, bezoutPartner, bezoutShift]
      have hnot : ¬ x.2.natAbs ≤ x.1.natAbs := not_le.mpr hdom
      simp only [hx_ne, ↓reduceIte, hnot]
      have hdiv := Int.mul_ediv_add_emod (bezoutRaw x).2 m
      by_cases hsign : 0 ≤ x.2
      · simp only [hsign, ↓reduceIte]
        have hxm : x.2 = m := by dsimp [m]; omega
        rw [hxm]; simp only [m, Int.natAbs_natCast]; linarith
      · simp only [hsign, ↓reduceIte]
        have hxm : x.2 = -m := by dsimp [m]; omega
        rw [hxm]; simp only [m, Int.natAbs_neg, Int.natAbs_natCast]; linarith
    have hv2_nn : 0 ≤ v.2 := by rw [hv2_eq]; exact Int.emod_nonneg _ hm_pos.ne'
    have hv2_lt : v.2 < m := by rw [hv2_eq]; exact Int.emod_lt_of_pos _ hm_pos
    have hv2_abs : v.2.natAbs ≤ x.2.natAbs - 1 := by
      have : (v.2.natAbs : ℤ) < (x.2.natAbs : ℤ) := by
        rwa [Int.natAbs_of_nonneg hv2_nn]
      have hlt_nat : v.2.natAbs < x.2.natAbs := Int.ofNat_lt.mp this
      omega
    have hv1_mul : x.2.natAbs * v.1.natAbs ≤ x.2.natAbs * x.2.natAbs := by
      have hid : x.2 * v.1 = x.1 * v.2 + (-1) := by
        unfold F1Int at hdet; linarith
      have habs := congrArg Int.natAbs hid
      rw [Int.natAbs_mul] at habs
      have hx1_le : x.1.natAbs ≤ x.2.natAbs - 1 := by omega
      calc x.2.natAbs * v.1.natAbs
          ≤ (x.1 * v.2).natAbs + (-1 : ℤ).natAbs := by
            rw [habs]; exact Int.natAbs_add_le _ _
        _ = x.1.natAbs * v.2.natAbs + 1 := by simp [Int.natAbs_mul]
        _ ≤ (x.2.natAbs - 1) * (x.2.natAbs - 1) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul hx1_le hv2_abs) 1
        _ ≤ x.2.natAbs * x.2.natAbs := by
            obtain ⟨k, hk⟩ : ∃ k, x.2.natAbs = k + 1 := ⟨x.2.natAbs - 1, by omega⟩
            rw [hk]; simp only [Nat.add_sub_cancel]; nlinarith
    have hv1_abs : v.1.natAbs ≤ x.2.natAbs := Nat.le_of_mul_le_mul_left hv1_mul hx2_pos
    rw [hmax_x]
    exact max_le hv1_abs (hv2_abs.trans (Nat.sub_le _ _))

/-- Exact `SL₂(ℤ)` shear decomposition `y = (F₁(x, y)) • v + (F₁(y, v)) • x` whenever `F₁(x, v) = 1`. -/

lemma sl2_decomp_eq {x v : ℤ × ℤ} (h : F1Int x v = 1) (y : ℤ × ℤ) :
    y = (F1Int x y * v.1 + F1Int y v * x.1, F1Int x y * v.2 + F1Int y v * x.2) := by
  ext
  · dsimp; unfold F1Int at h ⊢; linear_combination -y.1 * h
  · dsimp; unfold F1Int at h ⊢; linear_combination -y.2 * h

lemma F2Int_sl2_decomp {x v : ℤ × ℤ} (h : F1Int x v = 1) (y z : ℤ × ℤ) :
    F2Int x y z = F1Int x y * F2Int x v z + F1Int y v * sQuad z x := by
  have hy := sl2_decomp_eq h y
  conv_lhs => rw [hy]
  unfold F2Int sQuad
  dsimp only
  ring

lemma gcd_sl2_decomp {x v : ℤ × ℤ} (h : F1Int x v = 1) (y : ℤ × ℤ) :
    Int.gcd y.1 y.2 = Int.gcd (F1Int x y) (F1Int y v) := by
  apply Nat.dvd_antisymm
  · rw [← Int.ofNat_dvd]
    refine Int.dvd_coe_gcd ?_ ?_
    · unfold F1Int
      exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right y.1 y.2) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_left y.1 y.2) _)
    · unfold F1Int
      exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left y.1 y.2) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right y.1 y.2) _)
  · rw [← Int.ofNat_dvd]
    have hy := sl2_decomp_eq h y
    have hy1 : y.1 = F1Int x y * v.1 + F1Int y v * x.1 := congrArg Prod.fst hy
    have hy2 : y.2 = F1Int x y * v.2 + F1Int y v * x.2 := congrArg Prod.snd hy
    refine Int.dvd_coe_gcd ?_ ?_
    · rw [hy1]
      exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
    · rw [hy2]
      exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)

private lemma card_int_finset_of_natAbs_sub_le (P : Finset ℤ) (D : ℕ)
    (hD : ∀ a ∈ P, ∀ b ∈ P, (a - b).natAbs ≤ D) :
    P.card ≤ D + 1 := by
  by_cases hne : P.Nonempty
  · let p₀ := P.min' hne
    have hsub : P ⊆ Finset.Icc p₀ (p₀ + (D : ℤ)) := by
      intro a ha
      have hlo : p₀ ≤ a := Finset.min'_le P a ha
      have habs : (a - p₀).natAbs ≤ D := hD a ha p₀ (Finset.min'_mem P hne)
      have hhi : a ≤ p₀ + (D : ℤ) := by omega
      exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
    calc P.card ≤ (Finset.Icc p₀ (p₀ + (D : ℤ))).card := Finset.card_le_card hsub
      _ = D + 1 := by rw [Int.card_Icc]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-! ### Section 2: Universal `2D` Primitive Sublattice Rectangle Bound -/

/-- Axis-aligned integer rectangle `[-W₁, W₁] × [-W₂, W₂] ⊂ ℤ × ℤ`. -/

def intRect2 (W₁ W₂ : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(W₁ : ℤ)) (W₁ : ℤ)) ×ˢ (Finset.Icc (-(W₂ : ℤ)) (W₂ : ℤ))

lemma mem_intRect2_iff {W₁ W₂ : ℕ} {p : ℤ × ℤ} :
    p ∈ intRect2 W₁ W₂ ↔ p.1.natAbs ≤ W₁ ∧ p.2.natAbs ≤ W₂ := by
  simp only [intRect2, Finset.mem_product, Finset.mem_Icc]
  omega

private lemma int_smul_mem_of_add_sub {L : Set (ℤ × ℤ)}
    (h0 : (0, 0) ∈ L)
    (hadd : ∀ {u w}, u ∈ L → w ∈ L → (u.1 + w.1, u.2 + w.2) ∈ L)
    (hsub : ∀ {u w}, u ∈ L → w ∈ L → (u.1 - w.1, u.2 - w.2) ∈ L)
    {u : ℤ × ℤ} (hu : u ∈ L) (n : ℤ) :
    (n * u.1, n * u.2) ∈ L := by
  have hnat : ∀ k : ℕ, ((k : ℤ) * u.1, (k : ℤ) * u.2) ∈ L := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have := hadd ih hu
      convert this using 1
      ext <;> simp <;> ring
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact hnat k
  · have := hsub h0 (hnat k)
    convert this using 1
    ext <;> simp

private lemma prim_collinear_eq_or_neg {x y : ℤ × ℤ}
    (hx : Int.gcd x.1 x.2 = 1) (hy : Int.gcd y.1 y.2 = 1) (hcol : F1Int x y = 0) :
    y = x ∨ y = (-x.1, -x.2) := by
  have hdet := F1Int_bezoutPartner hx
  set v := bezoutPartner x
  have hy_eq := sl2_decomp_eq hdet y
  have hgcd := gcd_sl2_decomp hdet y
  rw [hy, hcol] at hgcd
  rw [hcol, zero_mul, zero_add, zero_mul, zero_add] at hy_eq
  have habs : (F1Int y v).natAbs = 1 := by simpa using hgcd.symm
  have hpm : F1Int y v = 1 ∨ F1Int y v = -1 := by omega
  rcases hpm with hp | hn
  · left; rw [hy_eq, hp]; simp
  · right; rw [hy_eq, hn]; simp

/-- **Universal `2D` Primitive Sublattice Rectangle Bound**:
For any subgroup `L ⊆ ℤ × ℤ` whose skew-determinants `F1Int u w` are all divisible by `e ≥ 1`
and any positive widths `W₁, W₂ ≥ 1`, `L ∩ ([-W₁, W₁] × [-W₂, W₂])` contains at most
`(12 * W₁ * W₂) / e + 2` primitive integer vectors. -/

theorem card_prim_sublattice_rect_le {L : Set (ℤ × ℤ)} {W₁ W₂ e : ℕ}
    (hW₁ : 1 ≤ W₁) (hW₂ : 1 ≤ W₂) (he : 1 ≤ e)
    (h0 : (0, 0) ∈ L)
    (hadd : ∀ {u w}, u ∈ L → w ∈ L → (u.1 + w.1, u.2 + w.2) ∈ L)
    (hsub : ∀ {u w}, u ∈ L → w ∈ L → (u.1 - w.1, u.2 - w.2) ∈ L)
    (hdet : ∀ {u w}, u ∈ L → w ∈ L → (e : ℤ) ∣ F1Int u w) :
    ((intRect2 W₁ W₂).filter fun x => x ∈ L ∧ Int.gcd x.1 x.2 = 1).card ≤
      (12 * W₁ * W₂) / e + 2 := by
  let S := (intRect2 W₁ W₂).filter fun x => x ∈ L ∧ Int.gcd x.1 x.2 = 1
  by_cases hSne : S.Nonempty
  · let A := (intRect2 W₁ W₂).filter fun w => w ∈ L ∧ w ≠ (0, 0)
    have hAne : A.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hSne
      obtain ⟨hrect, hL, hgcd⟩ := Finset.mem_filter.mp hx₀
      refine ⟨x₀, Finset.mem_filter.mpr ⟨hrect, hL, ?_⟩⟩
      rintro rfl; simp at hgcd
    let N : ℤ × ℤ → ℝ := fun w =>
      max ((w.1.natAbs : ℝ) / (W₁ : ℝ)) ((w.2.natAbs : ℝ) / (W₂ : ℝ))
    obtain ⟨b₁, hb₁A, hb₁_min⟩ := Finset.exists_min_image A N hAne
    obtain ⟨hb₁_rect, hb₁_L, hb₁_ne⟩ := Finset.mem_filter.mp hb₁A
    obtain ⟨hb₁_1, hb₁_2⟩ := mem_intRect2_iff.mp hb₁_rect
    have hW₁_pos : (0 : ℝ) < (W₁ : ℝ) := by exact_mod_cast hW₁
    have hW₂_pos : (0 : ℝ) < (W₂ : ℝ) := by exact_mod_cast hW₂
    have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
    set lam : ℝ := N b₁
    have hlam_pos : 0 < lam := by
      dsimp [lam, N]
      by_cases h1 : b₁.1 ≠ 0
      · exact lt_max_of_lt_left (div_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr h1)) hW₁_pos)
      · push Not at h1
        have h2 : b₁.2 ≠ 0 := fun h2 => hb₁_ne (Prod.ext h1 h2)
        exact lt_max_of_lt_right (div_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr h2)) hW₂_pos)
    have hlam_le1 : lam ≤ 1 := by
      dsimp [lam, N]
      refine max_le ?_ ?_
      · rw [div_le_one hW₁_pos]; exact_mod_cast hb₁_1
      · rw [div_le_one hW₂_pos]; exact_mod_cast hb₁_2
    -- Any `u ∈ L` with `F1Int b₁ u = 0` is an integer multiple `t • b₁`
    have hcol_mult : ∀ u ∈ L, F1Int b₁ u = 0 → ∃ t : ℤ, u = (t * b₁.1, t * b₁.2) := by
      set g := Int.gcd b₁.1 b₁.2
      have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero fun h0 =>
        hb₁_ne (Prod.ext (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h0).1)
          (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h0).2))
      let v₀ : ℤ × ℤ := (b₁.1 / (g : ℤ), b₁.2 / (g : ℤ))
      have hb₁_eq1 : b₁.1 = (g : ℤ) * v₀.1 := (Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm
      have hb₁_eq2 : b₁.2 = (g : ℤ) * v₀.2 := (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm
      have hv₀_gcd : Int.gcd v₀.1 v₀.2 = 1 := by
        have hmul : g * Int.gcd v₀.1 v₀.2 = g * 1 := by
          calc g * Int.gcd v₀.1 v₀.2
              = Int.gcd ((g : ℤ) * v₀.1) ((g : ℤ) * v₀.2) := by
                unfold Int.gcd; simp [Int.natAbs_mul, Nat.gcd_mul_left]
            _ = g * 1 := by rw [← hb₁_eq1, ← hb₁_eq2]; ring
        exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
      let w₀ := bezoutPartner v₀
      have hw₀_det : F1Int v₀ w₀ = 1 := F1Int_bezoutPartner hv₀_gcd
      intro u hu hFu
      have hFv₀ : F1Int v₀ u = 0 := by
        have : (g : ℤ) * F1Int v₀ u = 0 := by
          calc (g : ℤ) * F1Int v₀ u = F1Int b₁ u := by
                unfold F1Int; rw [hb₁_eq1, hb₁_eq2]; ring
            _ = 0 := hFu
        have hg_ne0 : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
        exact (mul_eq_zero.mp this).resolve_left hg_ne0
      set m := F1Int u w₀
      have hu_eq : u = (m * v₀.1, m * v₀.2) := by
        have hsd := sl2_decomp_eq hw₀_det u
        rw [hFv₀, zero_mul, zero_add, zero_mul, zero_add] at hsd
        exact hsd
      -- Show `(g : ℤ) ∣ m` by minimality of `N b₁` on `A`
      set d := Int.gcd (g : ℤ) m
      have hd_dvd_g : d ∣ g := by
        have : (d : ℤ) ∣ (g : ℤ) := Int.gcd_dvd_left (g : ℤ) m
        exact Int.ofNat_dvd.mp this
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd_g hg_pos
      have hd_le_g : d ≤ g := Nat.le_of_dvd hg_pos hd_dvd_g
      have hbez_d : (d : ℤ) = (g : ℤ) * Int.gcdA (g : ℤ) m + m * Int.gcdB (g : ℤ) m :=
        Int.gcd_eq_gcd_ab (g : ℤ) m
      let z_d : ℤ × ℤ := ((d : ℤ) * v₀.1, (d : ℤ) * v₀.2)
      have hz_d_L : z_d ∈ L := by
        have h1 := int_smul_mem_of_add_sub h0 hadd hsub hb₁_L (Int.gcdA (g : ℤ) m)
        have h2 := int_smul_mem_of_add_sub h0 hadd hsub hu (Int.gcdB (g : ℤ) m)
        have h3 := hadd h1 h2
        have heq_zd : z_d = (((Int.gcdA (g : ℤ) m) * b₁.1) + ((Int.gcdB (g : ℤ) m) * u.1),
            ((Int.gcdA (g : ℤ) m) * b₁.2) + ((Int.gcdB (g : ℤ) m) * u.2)) := by
          dsimp [z_d]; rw [hb₁_eq1, hb₁_eq2, hu_eq]; ext <;> dsimp
          · linear_combination hbez_d * v₀.1
          · linear_combination hbez_d * v₀.2
        rwa [heq_zd]
      have hz_d_ne : z_d ≠ (0, 0) := by
        intro hz0
        have hv0 : v₀ = (0, 0) := by
          have h1 : (d : ℤ) * v₀.1 = 0 := congrArg Prod.fst hz0
          have h2 : (d : ℤ) * v₀.2 = 0 := congrArg Prod.snd hz0
          have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
          exact Prod.ext ((mul_eq_zero.mp h1).resolve_left hd_ne)
            ((mul_eq_zero.mp h2).resolve_left hd_ne)
        rw [hv0] at hv₀_gcd; simp at hv₀_gcd
      have hz_d_rect : z_d ∈ intRect2 W₁ W₂ := by
        rw [mem_intRect2_iff]
        refine ⟨?_, ?_⟩
        · calc ((d : ℤ) * v₀.1).natAbs = d * v₀.1.natAbs := by simp [Int.natAbs_mul]
            _ ≤ g * v₀.1.natAbs := Nat.mul_le_mul_right _ hd_le_g
            _ = b₁.1.natAbs := by rw [hb₁_eq1]; simp [Int.natAbs_mul]
            _ ≤ W₁ := hb₁_1
        · calc ((d : ℤ) * v₀.2).natAbs = d * v₀.2.natAbs := by simp [Int.natAbs_mul]
            _ ≤ g * v₀.2.natAbs := Nat.mul_le_mul_right _ hd_le_g
            _ = b₁.2.natAbs := by rw [hb₁_eq2]; simp [Int.natAbs_mul]
            _ ≤ W₂ := hb₁_2
      have hz_d_A : z_d ∈ A := Finset.mem_filter.mpr ⟨hz_d_rect, hz_d_L, hz_d_ne⟩
      have hN_scale : N z_d = ((d : ℝ) / (g : ℝ)) * lam := by
        have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hd_div_nn : 0 ≤ (d : ℝ) / (g : ℝ) := by positivity
        have h1 : (z_d.1.natAbs : ℝ) / (W₁ : ℝ) =
            ((d : ℝ) / (g : ℝ)) * ((b₁.1.natAbs : ℝ) / (W₁ : ℝ)) := by
          have hb1_nat : b₁.1.natAbs = g * v₀.1.natAbs := by rw [hb₁_eq1]; simp [Int.natAbs_mul]
          have hzd_nat : z_d.1.natAbs = d * v₀.1.natAbs := by dsimp [z_d]; simp [Int.natAbs_mul]
          rw [hb1_nat, hzd_nat]; push_cast; field_simp [hg_ne, hW₁_pos.ne']
        have h2 : (z_d.2.natAbs : ℝ) / (W₂ : ℝ) =
            ((d : ℝ) / (g : ℝ)) * ((b₁.2.natAbs : ℝ) / (W₂ : ℝ)) := by
          have hb2_nat : b₁.2.natAbs = g * v₀.2.natAbs := by rw [hb₁_eq2]; simp [Int.natAbs_mul]
          have hzd_nat : z_d.2.natAbs = d * v₀.2.natAbs := by dsimp [z_d]; simp [Int.natAbs_mul]
          rw [hb2_nat, hzd_nat]; push_cast; field_simp [hg_ne, hW₂_pos.ne']
        dsimp [lam, N]
        rw [h1, h2, ← mul_max_of_nonneg _ _ hd_div_nn]
      have hmin := hb₁_min z_d hz_d_A
      change lam ≤ N z_d at hmin
      rw [hN_scale] at hmin
      have hd_ge_g : (1 : ℝ) ≤ (d : ℝ) / (g : ℝ) := by
        have := (le_mul_iff_one_le_left hlam_pos).mp hmin
        exact this
      have hg_le_d : g ≤ d := by
        have hgr : (g : ℝ) ≤ (d : ℝ) := (one_le_div (by exact_mod_cast hg_pos)).mp hd_ge_g
        exact_mod_cast hgr
      have hd_eq_g : d = g := le_antisymm hd_le_g hg_le_d
      have hg_dvd_m : (g : ℤ) ∣ m := by
        rw [← hd_eq_g]; exact Int.gcd_dvd_right (g : ℤ) m
      obtain ⟨t, ht⟩ := hg_dvd_m
      refine ⟨t, ?_⟩
      rw [hu_eq, ht, hb₁_eq1, hb₁_eq2]
      ext <;> dsimp <;> ring
    -- Split `S` into `S₀ = {x ∈ S | F1Int b₁ x = 0}` and `S₁ = {x ∈ S | F1Int b₁ x ≠ 0}`
    let S₀ := S.filter fun x => F1Int b₁ x = 0
    let S₁ := S.filter fun x => F1Int b₁ x ≠ 0
    have hS_part : S.card = S₀.card + S₁.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x
        simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hx
          by_cases h : F1Int b₁ x = 0
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · rw [Finset.disjoint_left]; intro x hx0 hx1
        exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx0).2
    -- `S₀.card ≤ 2`
    have hS₀_le : S₀.card ≤ 2 := by
      by_cases h0ne : S₀.Nonempty
      · obtain ⟨x₀, hx₀⟩ := h0ne
        obtain ⟨hx₀S, hx₀_col⟩ := Finset.mem_filter.mp hx₀
        have hx₀_gcd : Int.gcd x₀.1 x₀.2 = 1 := (Finset.mem_filter.mp hx₀S).2.2
        obtain ⟨t₀, ht₀⟩ := hcol_mult x₀ (Finset.mem_filter.mp hx₀S).2.1 hx₀_col
        have ht₀_ne : t₀ ≠ 0 := by
          rintro rfl; simp at ht₀; rw [ht₀] at hx₀_gcd; simp at hx₀_gcd
        have hsub0 : S₀ ⊆ ({x₀, (-x₀.1, -x₀.2)} : Finset (ℤ × ℤ)) := by
          intro y hy
          obtain ⟨hyS, hy_col⟩ := Finset.mem_filter.mp hy
          have hy_gcd : Int.gcd y.1 y.2 = 1 := (Finset.mem_filter.mp hyS).2.2
          obtain ⟨t₁, ht₁⟩ := hcol_mult y (Finset.mem_filter.mp hyS).2.1 hy_col
          have hxy_col : F1Int x₀ y = 0 := by
            rw [ht₀, ht₁]; unfold F1Int; dsimp; ring
          rcases prim_collinear_eq_or_neg hx₀_gcd hy_gcd hxy_col with rfl | rfl <;> simp
        exact (Finset.card_le_card hsub0).trans (Finset.card_insert_le _ _)
      · rw [Finset.not_nonempty_iff_eq_empty.mp h0ne, Finset.card_empty]; norm_num
    -- Fiber `S₁` by `k(x) = F1Int b₁ x / (e : ℤ)`
    let K_max : ℕ := Nat.floor ((2 * lam * (W₁ : ℝ) * (W₂ : ℝ)) / (e : ℝ))
    let K_set : Finset ℤ := (Finset.Icc (-(K_max : ℤ)) (K_max : ℤ)).erase 0
    have hK_set_card : (K_set.card : ℝ) ≤ (4 * lam * (W₁ : ℝ) * (W₂ : ℝ)) / (e : ℝ) := by
      have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(K_max : ℤ)) (K_max : ℤ) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hcard : K_set.card = 2 * K_max := by
        dsimp [K_set]
        rw [Finset.card_erase_of_mem h0_mem, Int.card_Icc]
        omega
      have hfl : ((K_max : ℕ) : ℝ) ≤ (2 * lam * (W₁ : ℝ) * (W₂ : ℝ)) / (e : ℝ) :=
        Nat.floor_le (by positivity)
      rw [hcard, Nat.cast_mul, Nat.cast_ofNat]
      exact le_trans (mul_le_mul_of_nonneg_left hfl (by norm_num)) (by ring_nf; exact le_rfl)
    have hk_mem : ∀ x ∈ S₁, F1Int b₁ x / (e : ℤ) ∈ K_set := by
      intro x hx
      obtain ⟨hxS, hFne⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx_rect, hx_L, _⟩ := Finset.mem_filter.mp hxS
      obtain ⟨hx_1, hx_2⟩ := mem_intRect2_iff.mp hx_rect
      have hdvd : (e : ℤ) ∣ F1Int b₁ x := hdet hb₁_L hx_L
      set k := F1Int b₁ x / (e : ℤ)
      have hFk : F1Int b₁ x = (e : ℤ) * k := (Int.mul_ediv_cancel' hdvd).symm
      have hk_ne : k ≠ 0 := fun hk0 => hFne (by rw [hFk, hk0, mul_zero])
      have hb₁_1_le : (b₁.1.natAbs : ℝ) ≤ lam * (W₁ : ℝ) := by
        have : (b₁.1.natAbs : ℝ) / (W₁ : ℝ) ≤ lam := le_max_left _ _
        rwa [div_le_iff₀ hW₁_pos] at this
      have hb₁_2_le : (b₁.2.natAbs : ℝ) ≤ lam * (W₂ : ℝ) := by
        have : (b₁.2.natAbs : ℝ) / (W₂ : ℝ) ≤ lam := le_max_right _ _
        rwa [div_le_iff₀ hW₂_pos] at this
      have hF_abs_le : ((F1Int b₁ x).natAbs : ℝ) ≤ 2 * lam * (W₁ : ℝ) * (W₂ : ℝ) := by
        have hnat_tri : (F1Int b₁ x).natAbs ≤ b₁.1.natAbs * W₂ + b₁.2.natAbs * W₁ := by
          unfold F1Int
          calc (b₁.1 * x.2 - b₁.2 * x.1).natAbs
              = (b₁.1 * x.2 + -(b₁.2 * x.1)).natAbs := by ring_nf
            _ ≤ (b₁.1 * x.2).natAbs + (-(b₁.2 * x.1)).natAbs := Int.natAbs_add_le _ _
            _ = b₁.1.natAbs * x.2.natAbs + b₁.2.natAbs * x.1.natAbs := by
                simp [Int.natAbs_mul]
            _ ≤ b₁.1.natAbs * W₂ + b₁.2.natAbs * W₁ :=
                Nat.add_le_add (Nat.mul_le_mul_left _ hx_2) (Nat.mul_le_mul_left _ hx_1)
        calc ((F1Int b₁ x).natAbs : ℝ)
            ≤ (b₁.1.natAbs : ℝ) * (W₂ : ℝ) + (b₁.2.natAbs : ℝ) * (W₁ : ℝ) := by
              exact_mod_cast hnat_tri
          _ ≤ (lam * (W₁ : ℝ)) * (W₂ : ℝ) + (lam * (W₂ : ℝ)) * (W₁ : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_right hb₁_1_le (Nat.cast_nonneg _))
                (mul_le_mul_of_nonneg_right hb₁_2_le (Nat.cast_nonneg _))
          _ = 2 * lam * (W₁ : ℝ) * (W₂ : ℝ) := by ring
      have hk_abs_le : k.natAbs ≤ K_max := by
        apply Nat.le_floor
        rw [le_div_iff₀ he_pos]
        have : ((F1Int b₁ x).natAbs : ℝ) = (e : ℝ) * (k.natAbs : ℝ) := by
          have : (F1Int b₁ x).natAbs = e * k.natAbs := by
            rw [hFk, Int.natAbs_mul, Int.natAbs_natCast]
          exact_mod_cast this
        linarith
      exact Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    -- Each fiber `F_k = {x ∈ S₁ | F1Int b₁ x / e = k}` has cardinality `≤ ⌊2 / lam⌋₊ + 1`
    let T_max : ℕ := Nat.floor (2 / lam)
    have hfiber_le : ∀ k ∈ K_set,
        (S₁.filter fun x => F1Int b₁ x / (e : ℤ) = k).card ≤ T_max + 1 := by
      intro k _
      set Fk := S₁.filter fun x => F1Int b₁ x / (e : ℤ) = k
      by_cases hFk_ne : Fk.Nonempty
      · obtain ⟨x₀, hx₀Fk⟩ := hFk_ne
        have hx₀_S₁ := (Finset.mem_filter.mp hx₀Fk).1
        have hx₀_k := (Finset.mem_filter.mp hx₀Fk).2
        have hx₀_S := (Finset.mem_filter.mp hx₀_S₁).1
        have hx₀_L := (Finset.mem_filter.mp hx₀_S).2.1
        have hx₀_F : F1Int b₁ x₀ = (e : ℤ) * k := by
          rw [← hx₀_k]
          exact (Int.mul_ediv_cancel' (hdet hb₁_L hx₀_L)).symm
        have hex_t : ∀ x ∈ Fk, ∃ t : ℤ, x = (x₀.1 + t * b₁.1, x₀.2 + t * b₁.2) := by
          intro x hxFk
          have hx_L := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxFk).1).1).2.1
          have hx_F : F1Int b₁ x = (e : ℤ) * k := by
            rw [← (Finset.mem_filter.mp hxFk).2]
            exact (Int.mul_ediv_cancel' (hdet hb₁_L hx_L)).symm
          have hdiff_L : (x.1 - x₀.1, x.2 - x₀.2) ∈ L := hsub hx_L hx₀_L
          have hdiff_col : F1Int b₁ (x.1 - x₀.1, x.2 - x₀.2) = 0 := by
            have : F1Int b₁ (x.1 - x₀.1, x.2 - x₀.2) = F1Int b₁ x - F1Int b₁ x₀ := by
              unfold F1Int; dsimp; ring
            rw [this, hx_F, hx₀_F, sub_self]
          obtain ⟨t, ht⟩ := hcol_mult _ hdiff_L hdiff_col
          refine ⟨t, Prod.ext ?_ ?_⟩
          · have := congrArg Prod.fst ht; dsimp at this ⊢; linarith
          · have := congrArg Prod.snd ht; dsimp at this ⊢; linarith
        let tFun : (ℤ × ℤ) → ℤ := fun x =>
          if h : x ∈ Fk then (hex_t x h).choose else 0
        have ht_spec : ∀ x ∈ Fk, x = (x₀.1 + tFun x * b₁.1, x₀.2 + tFun x * b₁.2) := by
          intro x hx
          simp only [tFun, hx, ↓reduceDIte]
          exact (hex_t x hx).choose_spec
        have ht_inj : Set.InjOn tFun (Fk : Set (ℤ × ℤ)) := by
          intro x₁ hx₁ x₂ hx₂ heq
          rw [ht_spec x₁ hx₁, ht_spec x₂ hx₂, heq]
        rw [← Finset.card_image_of_injOn ht_inj]
        refine card_int_finset_of_natAbs_sub_le (Fk.image tFun) T_max ?_
        intro t₁ ht₁ t₂ ht₂
        rcases Finset.mem_image.mp ht₁ with ⟨x₁, hx₁, rfl⟩
        rcases Finset.mem_image.mp ht₂ with ⟨x₂, hx₂, rfl⟩
        have h1 := ht_spec x₁ hx₁
        have h2 := ht_spec x₂ hx₂
        obtain ⟨hx₁_1, hx₁_2⟩ := mem_intRect2_iff.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).1).1
        obtain ⟨hx₂_1, hx₂_2⟩ := mem_intRect2_iff.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).1).1
        apply Nat.le_floor
        rw [le_div_iff₀ hlam_pos]
        have hd1 : (tFun x₁ - tFun x₂).natAbs * b₁.1.natAbs ≤ 2 * W₁ := by
          have hid : (tFun x₁ - tFun x₂) * b₁.1 = x₁.1 - x₂.1 := by
            have e1 := congrArg Prod.fst h1; have e2 := congrArg Prod.fst h2
            dsimp at e1 e2; linarith
          have habs := congrArg Int.natAbs hid
          rw [Int.natAbs_mul] at habs
          omega
        have hd2 : (tFun x₁ - tFun x₂).natAbs * b₁.2.natAbs ≤ 2 * W₂ := by
          have hid : (tFun x₁ - tFun x₂) * b₁.2 = x₁.2 - x₂.2 := by
            have e1 := congrArg Prod.snd h1; have e2 := congrArg Prod.snd h2
            dsimp at e1 e2; linarith
          have habs := congrArg Int.natAbs hid
          rw [Int.natAbs_mul] at habs
          omega
        have hd1_r : ((tFun x₁ - tFun x₂).natAbs : ℝ) * ((b₁.1.natAbs : ℝ) / (W₁ : ℝ)) ≤ 2 := by
          rw [← mul_div_assoc, div_le_iff₀ hW₁_pos]
          exact_mod_cast hd1
        have hd2_r : ((tFun x₁ - tFun x₂).natAbs : ℝ) * ((b₁.2.natAbs : ℝ) / (W₂ : ℝ)) ≤ 2 := by
          rw [← mul_div_assoc, div_le_iff₀ hW₂_pos]
          exact_mod_cast hd2
        dsimp [lam, N]
        rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]
        exact max_le hd1_r hd2_r
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFk_ne, Finset.card_empty]
        exact Nat.zero_le _
    have hS₁_part : S₁.card = ∑ k ∈ K_set, (S₁.filter fun x => F1Int b₁ x / (e : ℤ) = k).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hx => ⟨F1Int b₁ x / (e : ℤ), hk_mem x hx, hx, rfl⟩,
          fun ⟨_, _, hx, _⟩ => hx⟩
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    have hS₁_le_nat : S₁.card ≤ (12 * W₁ * W₂) / e := by
      rw [Nat.le_div_iff_mul_le he]
      have hS₁_mul : (S₁.card : ℝ) * (e : ℝ) ≤ 12 * (W₁ : ℝ) * (W₂ : ℝ) := by
        have hstep1 : S₁.card ≤ K_set.card * (T_max + 1) := by
          rw [hS₁_part]
          calc (∑ k ∈ K_set, (S₁.filter fun x => F1Int b₁ x / (e : ℤ) = k).card)
              ≤ ∑ _k ∈ K_set, (T_max + 1) := Finset.sum_le_sum hfiber_le
            _ = K_set.card * (T_max + 1) := by simp
        have hT_le : ((T_max + 1 : ℕ) : ℝ) ≤ 3 / lam := by
          have hfl : ((T_max : ℕ) : ℝ) ≤ 2 / lam := Nat.floor_le (by positivity)
          have hone : (1 : ℝ) ≤ 1 / lam := (one_le_div hlam_pos).mpr hlam_le1
          rw [Nat.cast_add, Nat.cast_one]
          calc ((T_max : ℕ) : ℝ) + 1 ≤ 2 / lam + 1 / lam := add_le_add hfl hone
            _ = 3 / lam := by ring
        calc (S₁.card : ℝ) * (e : ℝ)
            ≤ ((K_set.card : ℝ) * ((T_max + 1 : ℕ) : ℝ)) * (e : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hstep1) he_pos.le
          _ ≤ (((4 * lam * (W₁ : ℝ) * (W₂ : ℝ)) / (e : ℝ)) * (3 / lam)) * (e : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hK_set_card hT_le (by positivity) (by positivity)) he_pos.le
          _ = 12 * (W₁ : ℝ) * (W₂ : ℝ) := by
              field_simp [he_pos.ne', hlam_pos.ne']; ring
      exact_mod_cast hS₁_mul
    rw [hS_part]
    omega
  · change S.card ≤ (12 * W₁ * W₂) / e + 2
    rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]
    exact Nat.zero_le _

/-! ### Section 3: Folded Dyadic Conic Fiber Bound for Fixed `(x, z)` -/

/-- Folded `y`-fiber of canonical vectors `y` (`MaxNorm2 x ≤ MaxNorm2 y`) with `F₁(x, y) ≠ 0`,
`gcd(F₁, F₂) = e`, and `chartHeightNat x y z ≤ B_nat`. -/

def yFiberFoldedDiv (x z : ℤ × ℤ) (B_nat e : ℕ) : Finset (ℤ × ℤ) :=
  (intBox2 B_nat).filter fun y =>
    IsCanon2 y ∧ MaxNorm2 x ≤ MaxNorm2 y ∧ F1Int x y ≠ 0 ∧
      Int.gcd (F1Int x y) (F2Int x y z) = e ∧ chartHeightNat x y z ≤ B_nat

/-- Full folded `y`-fiber of canonical vectors `y` (`MaxNorm2 x ≤ MaxNorm2 y`) with `F₁(x, y) ≠ 0`
and `chartHeightNat x y z ≤ B_nat`. -/

def yFiberFolded (x z : ℤ × ℤ) (B_nat : ℕ) : Finset (ℤ × ℤ) :=
  (intBox2 B_nat).filter fun y =>
    IsCanon2 y ∧ MaxNorm2 x ≤ MaxNorm2 y ∧ F1Int x y ≠ 0 ∧ chartHeightNat x y z ≤ B_nat

lemma sum_pow_four_le_of_le {K : ℕ} {A : ℝ} (hA : 0 ≤ A) :
    (∑ j ∈ (Finset.range (K + 1)).filter (fun j => (4 : ℝ) ^ j ≤ A), (4 : ℝ) ^ j) ≤
      (4 / 3 : ℝ) * A := by
  set F := (Finset.range (K + 1)).filter (fun j => (4 : ℝ) ^ j ≤ A)
  by_cases hne : F.Nonempty
  · let m := F.max' hne
    have hm_le : (4 : ℝ) ^ m ≤ A := (Finset.mem_filter.mp (Finset.max'_mem F hne)).2
    have hsub : F ⊆ Finset.range (m + 1) := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' F j hj))
    have hgeom : ∀ n : ℕ, 3 * (∑ j ∈ Finset.range (n + 1), (4 : ℝ) ^ j) =
        (4 : ℝ) ^ (n + 1) - 1 := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
    calc (∑ j ∈ F, (4 : ℝ) ^ j)
        ≤ ∑ j ∈ Finset.range (m + 1), (4 : ℝ) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (4 / 3 : ℝ) * (4 : ℝ) ^ m := by
          have h := hgeom m
          rw [pow_succ] at h
          linarith
      _ ≤ (4 / 3 : ℝ) * A := mul_le_mul_of_nonneg_left hm_le (by norm_num)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity

lemma sum_inv_pow_four_le_of_gt {K : ℕ} {A : ℝ} (hA : 0 < A) :
    (∑ j ∈ (Finset.range (K + 1)).filter (fun j => A < (4 : ℝ) ^ j), ((4 : ℝ) ^ j)⁻¹) ≤
      (4 / 3 : ℝ) / A := by
  set F := (Finset.range (K + 1)).filter (fun j => A < (4 : ℝ) ^ j)
  by_cases hne : F.Nonempty
  · let m := F.min' hne
    have hm_gt : A < (4 : ℝ) ^ m := (Finset.mem_filter.mp (Finset.min'_mem F hne)).2
    have hgeom : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), ((4 : ℝ)⁻¹) ^ k) ≤ (4 / 3 : ℝ) := by
      intro n
      have hid : (3 / 4 : ℝ) * (∑ k ∈ Finset.range (n + 1), ((4 : ℝ)⁻¹) ^ k) =
          1 - ((4 : ℝ)⁻¹) ^ (n + 1) := by
        induction n with
        | zero => norm_num
        | succ n ih =>
          rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
          ring
      have hnn : (0 : ℝ) ≤ ((4 : ℝ)⁻¹) ^ (n + 1) := by positivity
      linarith
    have himg : F ⊆ (Finset.range (K + 1)).image (fun k => m + k) := by
      intro j hj
      have hjm : m ≤ j := Finset.min'_le F j hj
      have hjK : j < K + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact Finset.mem_image.mpr ⟨j - m, Finset.mem_range.mpr (by omega), by omega⟩
    calc (∑ j ∈ F, ((4 : ℝ) ^ j)⁻¹)
        ≤ ∑ j ∈ (Finset.range (K + 1)).image (fun k => m + k), ((4 : ℝ) ^ j)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
      _ = ∑ k ∈ Finset.range (K + 1), ((4 : ℝ) ^ (m + k))⁻¹ := by
          rw [Finset.sum_image (fun k₁ _ k₂ _ h => by omega)]
      _ = ((4 : ℝ) ^ m)⁻¹ * ∑ k ∈ Finset.range (K + 1), ((4 : ℝ)⁻¹) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_add, mul_inv, inv_pow]
      _ ≤ ((4 : ℝ) ^ m)⁻¹ * (4 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left (hgeom K) (by positivity)
      _ ≤ A⁻¹ * (4 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hA hm_gt.le) (by norm_num)
      _ = (4 / 3 : ℝ) / A := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity

lemma card_pow_four_band_le {K : ℕ} {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) :
    (((Finset.range (K + 1)).filter (fun j => A₁ < (4 : ℝ) ^ j ∧ (4 : ℝ) ^ j ≤ A₂)).card : ℝ) ≤
      1 + Real.log (max (A₂ / A₁) 1) := by
  set F := (Finset.range (K + 1)).filter (fun j => A₁ < (4 : ℝ) ^ j ∧ (4 : ℝ) ^ j ≤ A₂)
  have hlog_nn : 0 ≤ Real.log (max (A₂ / A₁) 1) := Real.log_nonneg (le_max_right _ _)
  by_cases hne : F.Nonempty
  · let j₀ := F.min' hne
    let j₁ := F.max' hne
    have hj₀_le : j₀ ≤ j₁ := Finset.min'_le F j₁ (Finset.max'_mem F hne)
    have hlo : A₁ < (4 : ℝ) ^ j₀ := (Finset.mem_filter.mp (Finset.min'_mem F hne)).2.1
    have hhi : (4 : ℝ) ^ j₁ ≤ A₂ := (Finset.mem_filter.mp (Finset.max'_mem F hne)).2.2
    have hsub : F ⊆ Finset.Icc j₀ j₁ := fun j hj =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le F j hj, Finset.le_max' F j hj⟩
    have hcard_nat : F.card ≤ j₁ - j₀ + 1 := by
      calc F.card ≤ (Finset.Icc j₀ j₁).card := Finset.card_le_card hsub
        _ = j₁ + 1 - j₀ := Nat.card_Icc j₀ j₁
        _ = j₁ - j₀ + 1 := by omega
    have hpow_le : (4 : ℝ) ^ (j₁ - j₀) ≤ max (A₂ / A₁) 1 := by
      have h1 : (4 : ℝ) ^ (j₁ - j₀) * A₁ ≤ A₂ := by
        calc (4 : ℝ) ^ (j₁ - j₀) * A₁
            ≤ (4 : ℝ) ^ (j₁ - j₀) * (4 : ℝ) ^ j₀ :=
              mul_le_mul_of_nonneg_left hlo.le (by positivity)
          _ = (4 : ℝ) ^ j₁ := by rw [← pow_add, Nat.sub_add_cancel hj₀_le]
          _ ≤ A₂ := hhi
      exact le_trans ((le_div_iff₀ hA₁).mpr h1) (le_max_left _ _)
    have hlog4_ge1 : (1 : ℝ) ≤ Real.log 4 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1 : ℝ) := by
        calc (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
          _ ≤ Real.exp (-1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) :=
              mul_le_mul h1 h1 (by norm_num) (Real.exp_nonneg _)
          _ = Real.exp (-1 : ℝ) := by rw [← Real.exp_add]; norm_num
      rw [Real.exp_neg] at h2
      have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have h3 := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 4) hexp_pos).mp h2
      norm_num at h3
      exact h3
    have hdiff_le : ((j₁ - j₀ : ℕ) : ℝ) ≤ Real.log (max (A₂ / A₁) 1) := by
      have hlog := Real.log_le_log (by positivity) hpow_le
      rw [Real.log_pow] at hlog
      have hnn : (0 : ℝ) ≤ ((j₁ - j₀ : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc (F.card : ℝ) ≤ ((j₁ - j₀ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ = 1 + ((j₁ - j₀ : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 1 + Real.log (max (A₂ / A₁) 1) := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    linarith

/-- **Folded Conic Fiber Bound at Fixed Divisor `e ∣ |sQuad z x|`**:
For canonical `x, z` with `sQuad z x ≠ 0`, `B_nat ≥ 1`, and `e ∣ |sQuad z x|`,
`#(yFiberFoldedDiv x z B_nat e) ≤ 40 · (B_nat / (X² Z²)) · (1 + log(max(4 X² Z / |sQuad z x|, 1)))`. -/

theorem card_y_fiber_folded_div_le {x z : ℤ × ℤ} {B_nat e : ℕ}
    (hx : IsCanon2 x) (hz : IsCanon2 z) (hsx : sQuad z x ≠ 0)
    (hB : 1 ≤ B_nat) (he_dvd : e ∣ (sQuad z x).natAbs) :
    ((yFiberFoldedDiv x z B_nat e).card : ℝ) ≤
      40 * ((B_nat : ℝ) / ((MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2)) *
        (1 + Real.log (max ((4 * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ)) /
          ((sQuad z x).natAbs : ℝ)) 1)) := by
  set X := MaxNorm2 x
  set Z := MaxNorm2 z
  set S := (sQuad z x).natAbs
  have hX_pos : 1 ≤ X := hx.maxNorm2_pos
  have hZ_pos : 1 ≤ Z := hz.maxNorm2_pos
  have hS_pos : 1 ≤ S := Int.natAbs_pos.mpr hsx
  have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd hS_pos
  set a' := S / e
  have ha'_eq : e * a' = S := Nat.mul_div_cancel' he_dvd
  have ha'_pos : 1 ≤ a' := Nat.div_pos (Nat.le_of_dvd hS_pos he_dvd) he_pos
  have hXr : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX_pos
  have hZr : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZ_pos
  have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
  have her : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
  have ha'r : (0 : ℝ) < (a' : ℝ) := by exact_mod_cast ha'_pos
  have hBr : (0 : ℝ) < (B_nat : ℝ) := by exact_mod_cast hB
  let v := bezoutPartner x
  have hv_det : F1Int x v = 1 := F1Int_bezoutPartner hx.1
  let K := Nat.log 2 B_nat
  let Shell (j : ℕ) : Finset (ℤ × ℤ) :=
    (yFiberFoldedDiv x z B_nat e).filter fun y => 2 ^ j ≤ MaxNorm2 y ∧ MaxNorm2 y < 2 ^ (j + 1)
  have hpart : (yFiberFoldedDiv x z B_nat e).card =
      ∑ j ∈ Finset.range (K + 1), (Shell j).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext y
      simp only [Shell, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hy
        obtain ⟨hy_box, hy_can, _, _, _, _⟩ := Finset.mem_filter.mp hy
        have hy_pos : 1 ≤ MaxNorm2 y := hy_can.maxNorm2_pos
        have hy_le_B : MaxNorm2 y ≤ B_nat := mem_intBox2_iff.mp hy_box
        let j := Nat.log 2 (MaxNorm2 y)
        refine ⟨j, Nat.lt_succ_of_le (Nat.log_mono_right hy_le_B), hy,
          Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩
      · rintro ⟨_, _, hy, _, _⟩; exact hy
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro y hy1 hy2
      obtain ⟨_, hlo1, hhi1⟩ := Finset.mem_filter.mp hy1
      obtain ⟨_, hlo2, hhi2⟩ := Finset.mem_filter.mp hy2
      rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
      · have : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) hlt
        omega
      · exact hne heq
      · have : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) hgt
        omega
  -- Bound each shell `(Shell j).card` simultaneously by all three regimes
  have hshell_bounds : ∀ j : ℕ,
      let Y₀ : ℝ := (2 : ℝ) ^ j
      ((Shell j).card : ℝ) ≤ (48 / (e : ℝ)) * Y₀ ^ 2 ∧
      ((Shell j).card : ℝ) ≤ (12 * (B_nat : ℝ)) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2) ∧
      ((Shell j).card : ℝ) ≤
        (8 * (B_nat : ℝ) ^ 2) / ((a' : ℝ) * (X : ℝ) ^ 2 * (Z : ℝ) ^ 3 * Y₀ ^ 2) := by
    intro j
    set Y₀_nat : ℕ := 2 ^ j
    have hY₀_pos : 1 ≤ Y₀_nat := Nat.one_le_pow j 2 (by norm_num)
    by_cases hne : (Shell j).Nonempty
    · obtain ⟨y₀, hy₀_sh⟩ := hne
      obtain ⟨hy₀_fib, hy₀_lo, hy₀_hi⟩ := Finset.mem_filter.mp hy₀_sh
      obtain ⟨_, hy₀_can, hX_le_y₀, hy₀_F1, hy₀_gcd, hy₀_H⟩ := Finset.mem_filter.mp hy₀_fib
      have hX_le_2Y₀ : X ≤ 2 * Y₀_nat := by rw [pow_succ'] at hy₀_hi; omega
      have ha'_XY₀Z_le : a' * X * Y₀_nat * Z ≤ 2 * B_nat := by
        have hbez_y₀ := sQuad_div_gcd_mul_sq_maxNorm2_right_le (z := z) hx.1 hy₀_can.1 hy₀_F1
        rw [hy₀_gcd] at hbez_y₀
        change a' * (MaxNorm2 y₀) ^ 2 * Z ≤ 2 * chartHeightNat x y₀ z at hbez_y₀
        calc a' * X * Y₀_nat * Z = a' * (X * Y₀_nat) * Z := by ring
          _ ≤ a' * (MaxNorm2 y₀ * MaxNorm2 y₀) * Z :=
              Nat.mul_le_mul_right Z (Nat.mul_le_mul_left a' (Nat.mul_le_mul hX_le_y₀ hy₀_lo))
          _ = a' * (MaxNorm2 y₀) ^ 2 * Z := by ring
          _ ≤ 2 * chartHeightNat x y₀ z := hbez_y₀
          _ ≤ 2 * B_nat := Nat.mul_le_mul_left 2 hy₀_H
      -- Bound `q' = F1Int x y / (e : ℤ)` and `p = F1Int y v`
      let Q_max : ℕ := min ((4 * X * Y₀_nat) / e) (B_nat / (X * Z ^ 2 * Y₀_nat))
      let Q_set : Finset ℤ := (Finset.Icc (-(Q_max : ℤ)) (Q_max : ℤ)).erase 0
      have hQ_card : Q_set.card = 2 * Q_max := by
        have h0 : (0 : ℤ) ∈ Finset.Icc (-(Q_max : ℤ)) (Q_max : ℤ) :=
          Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg Q_max), Int.natCast_nonneg Q_max⟩
        dsimp [Q_set]; rw [Finset.card_erase_of_mem h0, Int.card_Icc]
        generalize Q_max = qm; omega
      have hq'_mem : ∀ y ∈ Shell j, F1Int x y / (e : ℤ) ∈ Q_set := by
        intro y hy
        obtain ⟨hy_fib, hy_lo, hy_hi⟩ := Finset.mem_filter.mp hy
        obtain ⟨_, _, _, hy_F1, hy_gcd, hy_H⟩ := Finset.mem_filter.mp hy_fib
        rw [pow_succ'] at hy_hi
        have hdvd_q : (e : ℤ) ∣ F1Int x y := by
          rw [← hy_gcd]; exact Int.gcd_dvd_left _ _
        set q' := F1Int x y / (e : ℤ)
        have hq_eq : F1Int x y = (e : ℤ) * q' := (Int.mul_ediv_cancel' hdvd_q).symm
        have hq'_ne : q' ≠ 0 := fun h0 => hy_F1 (by rw [hq_eq, h0, mul_zero])
        have hq_abs : e * q'.natAbs = (F1Int x y).natAbs := by
          rw [hq_eq, Int.natAbs_mul, Int.natAbs_natCast]
        have hq'_1 : q'.natAbs ≤ (4 * X * Y₀_nat) / e := by
          rw [Nat.le_div_iff_mul_le he_pos, mul_comm, hq_abs]
          unfold F1Int
          calc (x.1 * y.2 - x.2 * y.1).natAbs
              = (x.1 * y.2 + -(x.2 * y.1)).natAbs := by ring_nf
            _ ≤ (x.1 * y.2).natAbs + (-(x.2 * y.1)).natAbs := Int.natAbs_add_le _ _
            _ = x.1.natAbs * y.2.natAbs + x.2.natAbs * y.1.natAbs := by simp [Int.natAbs_mul]
            _ ≤ X * (2 * Y₀_nat) + X * (2 * Y₀_nat) :=
                Nat.add_le_add
                  (Nat.mul_le_mul (le_max_left _ _) ((le_max_right _ _).trans hy_hi.le))
                  (Nat.mul_le_mul (le_max_right _ _) ((le_max_left _ _).trans hy_hi.le))
            _ = 4 * X * Y₀_nat := by ring
        have hq'_2 : q'.natAbs ≤ B_nat / (X * Z ^ 2 * Y₀_nat) := by
          rw [Nat.le_div_iff_mul_le (by positivity)]
          have hnum : e * chartHeightNat x y z =
              X * MaxNorm2 y * Z * max ((F1Int x y).natAbs * Z) (F2Int x y z).natAbs := by
            rw [← hy_gcd]; exact Nat.mul_div_cancel' (gcd_F1Int_F2Int_dvd_chartHeightNumer x y z)
          have hmul_e : e * (q'.natAbs * (X * Z ^ 2 * Y₀_nat)) ≤ e * B_nat := by
            calc e * (q'.natAbs * (X * Z ^ 2 * Y₀_nat))
                = X * Y₀_nat * Z * ((e * q'.natAbs) * Z) := by ring
              _ = X * Y₀_nat * Z * ((F1Int x y).natAbs * Z) := by rw [hq_abs]
              _ ≤ X * MaxNorm2 y * Z * max ((F1Int x y).natAbs * Z) (F2Int x y z).natAbs :=
                  Nat.mul_le_mul
                    (Nat.mul_le_mul_right Z (Nat.mul_le_mul_left X hy_lo))
                    (le_max_left _ _)
              _ = e * chartHeightNat x y z := hnum.symm
              _ ≤ e * B_nat := Nat.mul_le_mul_left e hy_H
          exact Nat.le_of_mul_le_mul_left hmul_e he_pos
        have hq'_le : q'.natAbs ≤ Q_max := le_min hq'_1 hq'_2
        exact Finset.mem_erase.mpr ⟨hq'_ne, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      let P_max : ℕ := min ((4 * Y₀_nat) / X) ((2 * B_nat) / (a' * X * Y₀_nat * Z))
      have hp_fiber_le : ∀ q' ∈ Q_set,
          ((Shell j).filter fun y => F1Int x y / (e : ℤ) = q').card ≤ P_max + 1 := by
        intro q' _
        set Fq := (Shell j).filter fun y => F1Int x y / (e : ℤ) = q'
        have hinj : Set.InjOn (fun y => F1Int y v) (Fq : Set (ℤ × ℤ)) := by
          intro y₁ hy₁ y₂ hy₂ hp_eq
          dsimp only at hp_eq
          have hq₁ : F1Int x y₁ = (e : ℤ) * q' := by
            have hy_fib := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₁).1).1
            have hdvd : (e : ℤ) ∣ F1Int x y₁ := by
              rw [← (Finset.mem_filter.mp hy_fib).2.2.2.2.1]; exact Int.gcd_dvd_left _ _
            rw [← (Finset.mem_filter.mp hy₁).2]
            exact (Int.mul_ediv_cancel' hdvd).symm
          have hq₂ : F1Int x y₂ = (e : ℤ) * q' := by
            have hy_fib := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₂).1).1
            have hdvd : (e : ℤ) ∣ F1Int x y₂ := by
              rw [← (Finset.mem_filter.mp hy_fib).2.2.2.2.1]; exact Int.gcd_dvd_left _ _
            rw [← (Finset.mem_filter.mp hy₂).2]
            exact (Int.mul_ediv_cancel' hdvd).symm
          rw [sl2_decomp_eq hv_det y₁, sl2_decomp_eq hv_det y₂, hq₁, hq₂, hp_eq]
        rw [← Finset.card_image_of_injOn hinj]
        refine card_int_finset_of_natAbs_sub_le (Fq.image fun y => F1Int y v) P_max ?_
        intro p₁ hp₁ p₂ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨y₁, hy₁, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨y₂, hy₂, rfl⟩
        obtain ⟨hy₁_sh, hq₁_div⟩ := Finset.mem_filter.mp hy₁
        obtain ⟨hy₂_sh, hq₂_div⟩ := Finset.mem_filter.mp hy₂
        obtain ⟨hy₁_fib, hy₁_lo, hy₁_hi⟩ := Finset.mem_filter.mp hy₁_sh
        obtain ⟨hy₂_fib, hy₂_lo, hy₂_hi⟩ := Finset.mem_filter.mp hy₂_sh
        rw [pow_succ'] at hy₁_hi hy₂_hi
        have hq₁ : F1Int x y₁ = (e : ℤ) * q' := by
          have hdvd : (e : ℤ) ∣ F1Int x y₁ := by
            rw [← (Finset.mem_filter.mp hy₁_fib).2.2.2.2.1]; exact Int.gcd_dvd_left _ _
          rw [← hq₁_div]; exact (Int.mul_ediv_cancel' hdvd).symm
        have hq₂ : F1Int x y₂ = (e : ℤ) * q' := by
          have hdvd : (e : ℤ) ∣ F1Int x y₂ := by
            rw [← (Finset.mem_filter.mp hy₂_fib).2.2.2.2.1]; exact Int.gcd_dvd_left _ _
          rw [← hq₂_div]; exact (Int.mul_ediv_cancel' hdvd).symm
        refine le_min ?_ ?_
        · rw [Nat.le_div_iff_mul_le hX_pos]
          have hd1 : (F1Int y₁ v - F1Int y₂ v).natAbs * x.1.natAbs ≤ 4 * Y₀_nat := by
            have hid : (F1Int y₁ v - F1Int y₂ v) * x.1 = y₁.1 - y₂.1 := by
              have e1 := congrArg Prod.fst (sl2_decomp_eq hv_det y₁)
              have e2 := congrArg Prod.fst (sl2_decomp_eq hv_det y₂)
              dsimp at e1 e2; rw [hq₁] at e1; rw [hq₂] at e2; linarith
            have habs := congrArg Int.natAbs hid
            rw [Int.natAbs_mul] at habs
            have h1 : y₁.1.natAbs < 2 * Y₀_nat := lt_of_le_of_lt (le_max_left _ _) hy₁_hi
            have h2 : y₂.1.natAbs < 2 * Y₀_nat := lt_of_le_of_lt (le_max_left _ _) hy₂_hi
            omega
          have hd2 : (F1Int y₁ v - F1Int y₂ v).natAbs * x.2.natAbs ≤ 4 * Y₀_nat := by
            have hid : (F1Int y₁ v - F1Int y₂ v) * x.2 = y₁.2 - y₂.2 := by
              have e1 := congrArg Prod.snd (sl2_decomp_eq hv_det y₁)
              have e2 := congrArg Prod.snd (sl2_decomp_eq hv_det y₂)
              dsimp at e1 e2; rw [hq₁] at e1; rw [hq₂] at e2; linarith
            have habs := congrArg Int.natAbs hid
            rw [Int.natAbs_mul] at habs
            have h1 : y₁.2.natAbs < 2 * Y₀_nat := lt_of_le_of_lt (le_max_right _ _) hy₁_hi
            have h2 : y₂.2.natAbs < 2 * Y₀_nat := lt_of_le_of_lt (le_max_right _ _) hy₂_hi
            omega
          change (F1Int y₁ v - F1Int y₂ v).natAbs * max x.1.natAbs x.2.natAbs ≤ 4 * Y₀_nat
          rcases max_choice x.1.natAbs x.2.natAbs with hm | hm <;> rw [hm]
          · exact hd1
          · exact hd2
        · rw [Nat.le_div_iff_mul_le (by positivity)]
          have hF2_bound : ∀ y : ℤ × ℤ, y ∈ yFiberFoldedDiv x z B_nat e →
              Y₀_nat ≤ MaxNorm2 y → X * Y₀_nat * Z * (F2Int x y z).natAbs ≤ e * B_nat := by
            intro y hy_f hy_l
            obtain ⟨_, _, _, _, hy_g, hy_h⟩ := Finset.mem_filter.mp hy_f
            have hnum : e * chartHeightNat x y z =
                X * MaxNorm2 y * Z * max ((F1Int x y).natAbs * Z) (F2Int x y z).natAbs := by
              rw [← hy_g]; exact Nat.mul_div_cancel' (gcd_F1Int_F2Int_dvd_chartHeightNumer x y z)
            calc X * Y₀_nat * Z * (F2Int x y z).natAbs
                ≤ X * MaxNorm2 y * Z * max ((F1Int x y).natAbs * Z) (F2Int x y z).natAbs :=
                  Nat.mul_le_mul (Nat.mul_le_mul_right Z (Nat.mul_le_mul_left X hy_l))
                    (le_max_right _ _)
              _ = e * chartHeightNat x y z := hnum.symm
              _ ≤ e * B_nat := Nat.mul_le_mul_left e hy_h
          have hf1 := hF2_bound y₁ hy₁_fib hy₁_lo
          have hf2 := hF2_bound y₂ hy₂_fib hy₂_lo
          have hid_F2 : (F1Int y₁ v - F1Int y₂ v) * sQuad z x =
              F2Int x y₁ z - F2Int x y₂ z := by
            rw [F2Int_sl2_decomp hv_det y₁ z, F2Int_sl2_decomp hv_det y₂ z, hq₁, hq₂]
            ring
          have habs_F2 : (F1Int y₁ v - F1Int y₂ v).natAbs * S ≤
              (F2Int x y₁ z).natAbs + (F2Int x y₂ z).natAbs := by
            have habs := congrArg Int.natAbs hid_F2
            rw [Int.natAbs_mul] at habs
            have habs' : (F1Int y₁ v - F1Int y₂ v).natAbs * S =
                (F2Int x y₁ z - F2Int x y₂ z).natAbs := habs
            calc (F1Int y₁ v - F1Int y₂ v).natAbs * S
                = (F2Int x y₁ z + -(F2Int x y₂ z)).natAbs := by rw [habs', sub_eq_add_neg]
              _ ≤ (F2Int x y₁ z).natAbs + (-(F2Int x y₂ z)).natAbs := Int.natAbs_add_le _ _
              _ = (F2Int x y₁ z).natAbs + (F2Int x y₂ z).natAbs := by simp
          have hmul_e : e * ((F1Int y₁ v - F1Int y₂ v).natAbs * (a' * X * Y₀_nat * Z)) ≤
              e * (2 * B_nat) := by
            calc e * ((F1Int y₁ v - F1Int y₂ v).natAbs * (a' * X * Y₀_nat * Z))
                = X * Y₀_nat * Z * ((F1Int y₁ v - F1Int y₂ v).natAbs * (e * a')) := by ring
              _ = X * Y₀_nat * Z * ((F1Int y₁ v - F1Int y₂ v).natAbs * S) := by rw [ha'_eq]
              _ ≤ X * Y₀_nat * Z * ((F2Int x y₁ z).natAbs + (F2Int x y₂ z).natAbs) :=
                  Nat.mul_le_mul_left _ habs_F2
              _ = X * Y₀_nat * Z * (F2Int x y₁ z).natAbs +
                    X * Y₀_nat * Z * (F2Int x y₂ z).natAbs := by ring
              _ ≤ e * B_nat + e * B_nat := Nat.add_le_add hf1 hf2
              _ = e * (2 * B_nat) := by ring
          exact Nat.le_of_mul_le_mul_left hmul_e he_pos
      have hsh_le_nat : (Shell j).card ≤ (2 * Q_max) * (P_max + 1) := by
        have hsum_eq : (Shell j).card =
            ∑ q' ∈ Q_set, ((Shell j).filter fun y => F1Int x y / (e : ℤ) = q').card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext y
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            exact ⟨fun hy => ⟨F1Int x y / (e : ℤ), hq'_mem y hy, hy, rfl⟩,
              fun ⟨_, _, hy, _⟩ => hy⟩
          · intro q₁ _ q₂ _ hne_q
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro y hy1 hy2
            exact hne_q ((Finset.mem_filter.mp hy1).2.symm.trans (Finset.mem_filter.mp hy2).2)
        rw [hsum_eq, ← hQ_card]
        calc (∑ q' ∈ Q_set, ((Shell j).filter fun y => F1Int x y / (e : ℤ) = q').card)
            ≤ ∑ _q' ∈ Q_set, (P_max + 1) := Finset.sum_le_sum hp_fiber_le
          _ = Q_set.card * (P_max + 1) := by simp
      -- Cast `Q_max` and `P_max + 1` bounds to `ℝ`
      set Y₀ : ℝ := (2 : ℝ) ^ j
      have hY₀_eq : (Y₀_nat : ℝ) = Y₀ := by dsimp [Y₀_nat, Y₀]; push_cast; rfl
      have hY₀_rpos : 0 < Y₀ := by positivity
      have hQ1 : (2 * Q_max : ℝ) ≤ (8 * (X : ℝ) * Y₀) / (e : ℝ) := by
        have h1 : Q_max ≤ (4 * X * Y₀_nat) / e := min_le_left _ _
        have h2 : Q_max * e ≤ 4 * X * Y₀_nat := (Nat.le_div_iff_mul_le he_pos).mp h1
        have h3 : (Q_max : ℝ) * (e : ℝ) ≤ 4 * (X : ℝ) * Y₀ := by
          rw [← hY₀_eq]; exact_mod_cast h2
        rw [le_div_iff₀ her]; linarith
      have hQ2 : (2 * Q_max : ℝ) ≤ (2 * (B_nat : ℝ)) / ((X : ℝ) * (Z : ℝ) ^ 2 * Y₀) := by
        have h1 : Q_max ≤ B_nat / (X * Z ^ 2 * Y₀_nat) := min_le_right _ _
        have h2 : Q_max * (X * Z ^ 2 * Y₀_nat) ≤ B_nat :=
          (Nat.le_div_iff_mul_le (by positivity)).mp h1
        have h3 : (Q_max : ℝ) * ((X : ℝ) * (Z : ℝ) ^ 2 * Y₀) ≤ (B_nat : ℝ) := by
          rw [← hY₀_eq]; exact_mod_cast h2
        rw [le_div_iff₀ (by positivity)]; linarith
      have hP1 : ((P_max + 1 : ℕ) : ℝ) ≤ (6 * Y₀) / (X : ℝ) := by
        have h1 : P_max ≤ (4 * Y₀_nat) / X := min_le_left _ _
        have h2 : P_max * X ≤ 4 * Y₀_nat := (Nat.le_div_iff_mul_le hX_pos).mp h1
        have h3 : (P_max : ℝ) * (X : ℝ) ≤ 4 * Y₀ := by rw [← hY₀_eq]; exact_mod_cast h2
        have h4 : (X : ℝ) ≤ 2 * Y₀ := by rw [← hY₀_eq]; exact_mod_cast hX_le_2Y₀
        rw [le_div_iff₀ hXr]; push_cast; linarith
      have hP2 : ((P_max + 1 : ℕ) : ℝ) ≤
          (4 * (B_nat : ℝ)) / ((a' : ℝ) * (X : ℝ) * Y₀ * (Z : ℝ)) := by
        have h1 : P_max ≤ (2 * B_nat) / (a' * X * Y₀_nat * Z) := min_le_right _ _
        have h2 : P_max * (a' * X * Y₀_nat * Z) ≤ 2 * B_nat :=
          (Nat.le_div_iff_mul_le (by positivity)).mp h1
        have h3 : (P_max : ℝ) * ((a' : ℝ) * (X : ℝ) * Y₀ * (Z : ℝ)) ≤ 2 * (B_nat : ℝ) := by
          rw [← hY₀_eq]; exact_mod_cast h2
        have h4 : (a' : ℝ) * (X : ℝ) * Y₀ * (Z : ℝ) ≤ 2 * (B_nat : ℝ) := by
          rw [← hY₀_eq]; exact_mod_cast ha'_XY₀Z_le
        rw [le_div_iff₀ (by positivity)]; push_cast; linarith
      have hsh_r : ((Shell j).card : ℝ) ≤ (2 * (Q_max : ℝ)) * ((P_max + 1 : ℕ) : ℝ) := by
        have hc : ((Shell j).card : ℝ) ≤ (((2 * Q_max) * (P_max + 1) : ℕ) : ℝ) := by
          exact_mod_cast hsh_le_nat
        push_cast at hc ⊢; linarith
      refine ⟨?_, ?_, ?_⟩
      · calc ((Shell j).card : ℝ)
            ≤ ((8 * (X : ℝ) * Y₀) / (e : ℝ)) * ((6 * Y₀) / (X : ℝ)) :=
              hsh_r.trans (mul_le_mul hQ1 hP1 (by positivity) (by positivity))
          _ = (48 / (e : ℝ)) * Y₀ ^ 2 := by field_simp [her.ne', hXr.ne']; ring
      · calc ((Shell j).card : ℝ)
            ≤ ((2 * (B_nat : ℝ)) / ((X : ℝ) * (Z : ℝ) ^ 2 * Y₀)) * ((6 * Y₀) / (X : ℝ)) :=
              hsh_r.trans (mul_le_mul hQ2 hP1 (by positivity) (by positivity))
          _ = (12 * (B_nat : ℝ)) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2) := by
              field_simp [hXr.ne', hZr.ne', hY₀_rpos.ne']; ring
      · calc ((Shell j).card : ℝ)
            ≤ ((2 * (B_nat : ℝ)) / ((X : ℝ) * (Z : ℝ) ^ 2 * Y₀)) *
                ((4 * (B_nat : ℝ)) / ((a' : ℝ) * (X : ℝ) * Y₀ * (Z : ℝ))) :=
              hsh_r.trans (mul_le_mul hQ2 hP2 (by positivity) (by positivity))
          _ = (8 * (B_nat : ℝ) ^ 2) / ((a' : ℝ) * (X : ℝ) ^ 2 * (Z : ℝ) ^ 3 * Y₀ ^ 2) := by
              field_simp [hXr.ne', hZr.ne', ha'r.ne', hY₀_rpos.ne']; ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      exact ⟨by positivity, by positivity, by positivity⟩
  -- Sum the 3 regimes over `j ∈ Finset.range (K + 1)`
  let A₁ : ℝ := ((e : ℝ) * (B_nat : ℝ)) / (4 * (X : ℝ) ^ 2 * (Z : ℝ) ^ 2)
  let A₂ : ℝ := ((e : ℝ) * (B_nat : ℝ)) / ((S : ℝ) * (Z : ℝ))
  have hA₁_pos : 0 < A₁ := by dsimp [A₁]; positivity
  have hA₂_pos : 0 < A₂ := by dsimp [A₂]; positivity
  have ha'_cast : (a' : ℝ) = (S : ℝ) / (e : ℝ) := by
    have : (e : ℝ) * (a' : ℝ) = (S : ℝ) := by exact_mod_cast ha'_eq
    rw [eq_div_iff her.ne']; linarith
  have hpow4 : ∀ j : ℕ, ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := fun j => by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  let J₁ := (Finset.range (K + 1)).filter (fun j => (4 : ℝ) ^ j ≤ A₁)
  let J₂ := (Finset.range (K + 1)).filter (fun j => A₁ < (4 : ℝ) ^ j ∧ (4 : ℝ) ^ j ≤ A₂)
  let J₃ := (Finset.range (K + 1)).filter (fun j => A₂ < (4 : ℝ) ^ j)
  have hcov : Finset.range (K + 1) ⊆ J₁ ∪ (J₂ ∪ J₃) := by
    intro j hj
    simp only [J₁, J₂, J₃, Finset.mem_union, Finset.mem_filter]
    rcases le_or_gt ((4 : ℝ) ^ j) A₁ with h1 | h1
    · exact Or.inl ⟨hj, h1⟩
    · rcases le_or_gt ((4 : ℝ) ^ j) A₂ with h2 | h2
      · exact Or.inr (Or.inl ⟨hj, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨hj, h2⟩)
  have hsum1 : (∑ j ∈ J₁, ((Shell j).card : ℝ)) ≤
      16 * ((B_nat : ℝ) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2)) := by
    calc (∑ j ∈ J₁, ((Shell j).card : ℝ))
        ≤ ∑ j ∈ J₁, (48 / (e : ℝ)) * (4 : ℝ) ^ j := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h := (hshell_bounds j).1
          rwa [hpow4 j] at h
      _ = (48 / (e : ℝ)) * ∑ j ∈ J₁, (4 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ (48 / (e : ℝ)) * ((4 / 3 : ℝ) * A₁) :=
          mul_le_mul_of_nonneg_left (sum_pow_four_le_of_le hA₁_pos.le) (by positivity)
      _ = 16 * ((B_nat : ℝ) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2)) := by
          dsimp [A₁]; field_simp [her.ne', hXr.ne', hZr.ne']; ring
  have hsum2 : (∑ j ∈ J₂, ((Shell j).card : ℝ)) ≤
      12 * ((B_nat : ℝ) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2)) *
        (1 + Real.log (max ((4 * (X : ℝ) ^ 2 * (Z : ℝ)) / (S : ℝ)) 1)) := by
    have hrat : A₂ / A₁ = (4 * (X : ℝ) ^ 2 * (Z : ℝ)) / (S : ℝ) := by
      dsimp [A₁, A₂]; field_simp [her.ne', hBr.ne', hXr.ne', hZr.ne', hSr.ne']
    calc (∑ j ∈ J₂, ((Shell j).card : ℝ))
        ≤ ∑ _j ∈ J₂, (12 * (B_nat : ℝ)) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2) :=
          Finset.sum_le_sum fun j _ => (hshell_bounds j).2.1
      _ = (J₂.card : ℝ) * ((12 * (B_nat : ℝ)) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2)) := by simp
      _ ≤ (1 + Real.log (max (A₂ / A₁) 1)) *
            ((12 * (B_nat : ℝ)) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (card_pow_four_band_le hA₁_pos) (by positivity)
      _ = 12 * ((B_nat : ℝ) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2)) *
            (1 + Real.log (max ((4 * (X : ℝ) ^ 2 * (Z : ℝ)) / (S : ℝ)) 1)) := by
          rw [hrat]; ring
  have hsum3 : (∑ j ∈ J₃, ((Shell j).card : ℝ)) ≤
      12 * ((B_nat : ℝ) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2)) := by
    calc (∑ j ∈ J₃, ((Shell j).card : ℝ))
        ≤ ∑ j ∈ J₃, ((8 * (B_nat : ℝ) ^ 2) /
            ((a' : ℝ) * (X : ℝ) ^ 2 * (Z : ℝ) ^ 3)) * ((4 : ℝ) ^ j)⁻¹ := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc ((Shell j).card : ℝ)
              ≤ (8 * (B_nat : ℝ) ^ 2) /
                  ((a' : ℝ) * (X : ℝ) ^ 2 * (Z : ℝ) ^ 3 * ((2 : ℝ) ^ j) ^ 2) :=
                (hshell_bounds j).2.2
            _ = ((8 * (B_nat : ℝ) ^ 2) /
                  ((a' : ℝ) * (X : ℝ) ^ 2 * (Z : ℝ) ^ 3)) * ((4 : ℝ) ^ j)⁻¹ := by
                rw [hpow4 j]; ring
      _ = ((8 * (B_nat : ℝ) ^ 2) / ((a' : ℝ) * (X : ℝ) ^ 2 * (Z : ℝ) ^ 3)) *
            ∑ j ∈ J₃, ((4 : ℝ) ^ j)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ ((8 * (B_nat : ℝ) ^ 2) / ((a' : ℝ) * (X : ℝ) ^ 2 * (Z : ℝ) ^ 3)) *
            ((4 / 3 : ℝ) / A₂) :=
          mul_le_mul_of_nonneg_left (sum_inv_pow_four_le_of_gt hA₂_pos) (by positivity)
      _ = (32 / 3 : ℝ) * ((B_nat : ℝ) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2)) := by
          dsimp [A₂]; rw [ha'_cast]
          field_simp [her.ne', hBr.ne', hXr.ne', hZr.ne', hSr.ne']; ring
      _ ≤ 12 * ((B_nat : ℝ) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hlog_nn : 0 ≤ Real.log (max ((4 * (X : ℝ) ^ 2 * (Z : ℝ)) / (S : ℝ)) 1) :=
    Real.log_nonneg (le_max_right _ _)
  rw [hpart, Nat.cast_sum]
  calc (∑ j ∈ Finset.range (K + 1), ((Shell j).card : ℝ))
      ≤ ∑ j ∈ J₁ ∪ (J₂ ∪ J₃), ((Shell j).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => Nat.cast_nonneg _)
    _ = (∑ j ∈ J₁, ((Shell j).card : ℝ)) +
          ((∑ j ∈ J₂, ((Shell j).card : ℝ)) + (∑ j ∈ J₃, ((Shell j).card : ℝ))) := by
        have hd23 : Disjoint J₂ J₃ := by
          rw [Finset.disjoint_left]; intro j h2 h3
          linarith [(Finset.mem_filter.mp h2).2.2, (Finset.mem_filter.mp h3).2]
        have hd1 : Disjoint J₁ (J₂ ∪ J₃) := by
          rw [Finset.disjoint_left]; intro j h1 h23
          have hj1 := (Finset.mem_filter.mp h1).2
          rcases Finset.mem_union.mp h23 with h2 | h3
          · linarith [(Finset.mem_filter.mp h2).2.1]
          · have : A₁ ≤ A₂ := by
              dsimp [A₁, A₂]
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hS_le : S ≤ 2 * Z * X ^ 2 := by
                dsimp [S, sQuad]
                calc (z.2 * x.1 ^ 2 - z.1 * x.2 ^ 2).natAbs
                    = (z.2 * x.1 ^ 2 + -(z.1 * x.2 ^ 2)).natAbs := by rw [sub_eq_add_neg]
                  _ ≤ (z.2 * x.1 ^ 2).natAbs + (-(z.1 * x.2 ^ 2)).natAbs := Int.natAbs_add_le _ _
                  _ = z.2.natAbs * x.1.natAbs ^ 2 + z.1.natAbs * x.2.natAbs ^ 2 := by
                      simp [Int.natAbs_mul, Int.natAbs_pow]
                  _ ≤ Z * X ^ 2 + Z * X ^ 2 :=
                      Nat.add_le_add
                        (Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_left (le_max_left _ _) 2))
                        (Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_left (le_max_right _ _) 2))
                  _ = 2 * Z * X ^ 2 := by ring
              have hSr_le : (S : ℝ) ≤ 2 * (Z : ℝ) * (X : ℝ) ^ 2 := by exact_mod_cast hS_le
              have hSZ : (S : ℝ) * (Z : ℝ) ≤ 4 * (X : ℝ) ^ 2 * (Z : ℝ) ^ 2 := by nlinarith
              exact mul_le_mul_of_nonneg_left hSZ (by positivity)
            linarith [(Finset.mem_filter.mp h3).2]
        rw [Finset.sum_union hd1, Finset.sum_union hd23]
    _ ≤ 16 * ((B_nat : ℝ) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2)) +
          (12 * ((B_nat : ℝ) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2)) *
            (1 + Real.log (max ((4 * (X : ℝ) ^ 2 * (Z : ℝ)) / (S : ℝ)) 1)) +
          12 * ((B_nat : ℝ) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2))) :=
        add_le_add hsum1 (add_le_add hsum2 hsum3)
    _ ≤ 40 * ((B_nat : ℝ) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2)) *
          (1 + Real.log (max ((4 * (X : ℝ) ^ 2 * (Z : ℝ)) / (S : ℝ)) 1)) := by
        have hbase_nn : 0 ≤ (B_nat : ℝ) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2) := by positivity
        nlinarith

private lemma card_yFiberFoldedDiv_dyadic_core_le {x z : ℤ × ℤ} {B_nat e Y₀_nat Q_cap : ℕ}
    (hx : IsCanon2 x) (hz : IsCanon2 z) (hsx : sQuad z x ≠ 0)
    (he_dvd : e ∣ (sQuad z x).natAbs) (hY₀ : 1 ≤ Y₀_nat)
    {Sh : Finset (ℤ × ℤ)}
    (hSh_sub : ∀ y ∈ Sh,
      y ∈ yFiberFoldedDiv x z B_nat e ∧ Y₀_nat ≤ MaxNorm2 y ∧ MaxNorm2 y < 2 * Y₀_nat ∧
        (F1Int x y).natAbs ≤ Q_cap * e) :
    let X := MaxNorm2 x
    let Z := MaxNorm2 z
    let a' := (sQuad z x).natAbs / e
    let Q_max : ℕ := min Q_cap (min ((4 * X * Y₀_nat) / e) (B_nat / (X * Z ^ 2 * Y₀_nat)))
    (Sh.card : ℝ) ≤
      (2 * (Q_max : ℝ)) *
        min ((6 * (Y₀_nat : ℝ)) / (X : ℝ))
          ((4 * (B_nat : ℝ)) / ((a' : ℝ) * (X : ℝ) * (Y₀_nat : ℝ) * (Z : ℝ))) := by
  intro X Z a' Q_max
  set S := (sQuad z x).natAbs
  have hX_pos : 1 ≤ X := hx.maxNorm2_pos
  have hZ_pos : 1 ≤ Z := hz.maxNorm2_pos
  have hS_pos : 1 ≤ S := Int.natAbs_pos.mpr hsx
  have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd hS_pos
  have ha'_eq : e * a' = S := Nat.mul_div_cancel' he_dvd
  have ha'_pos : 1 ≤ a' := Nat.div_pos (Nat.le_of_dvd hS_pos he_dvd) he_pos
  have hXr : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX_pos
  have hZr : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZ_pos
  have ha'r : (0 : ℝ) < (a' : ℝ) := by exact_mod_cast ha'_pos
  have hY₀_r : (0 : ℝ) < (Y₀_nat : ℝ) := by exact_mod_cast hY₀
  let v := bezoutPartner x
  have hv_det : F1Int x v = 1 := F1Int_bezoutPartner hx.1
  by_cases hne : Sh.Nonempty
  · obtain ⟨y₀, hy₀_sh⟩ := hne
    obtain ⟨hy₀_fib, hy₀_lo, hy₀_hi, _⟩ := hSh_sub y₀ hy₀_sh
    obtain ⟨_, hy₀_can, hX_le_y₀, hy₀_F1, hy₀_gcd, hy₀_H⟩ := Finset.mem_filter.mp hy₀_fib
    have hX_le_2Y₀ : X ≤ 2 * Y₀_nat := by omega
    have ha'_XY₀Z_le : a' * X * Y₀_nat * Z ≤ 2 * B_nat := by
      have hbez_y₀ := sQuad_div_gcd_mul_sq_maxNorm2_right_le (z := z) hx.1 hy₀_can.1 hy₀_F1
      rw [hy₀_gcd] at hbez_y₀
      change a' * (MaxNorm2 y₀) ^ 2 * Z ≤ 2 * chartHeightNat x y₀ z at hbez_y₀
      calc a' * X * Y₀_nat * Z = a' * (X * Y₀_nat) * Z := by ring
        _ ≤ a' * (MaxNorm2 y₀ * MaxNorm2 y₀) * Z :=
            Nat.mul_le_mul_right Z (Nat.mul_le_mul_left a' (Nat.mul_le_mul hX_le_y₀ hy₀_lo))
        _ = a' * (MaxNorm2 y₀) ^ 2 * Z := by ring
        _ ≤ 2 * chartHeightNat x y₀ z := hbez_y₀
        _ ≤ 2 * B_nat := Nat.mul_le_mul_left 2 hy₀_H
    let Q_set : Finset ℤ := (Finset.Icc (-(Q_max : ℤ)) (Q_max : ℤ)).erase 0
    have hQ_card : Q_set.card = 2 * Q_max := by
      have h0 : (0 : ℤ) ∈ Finset.Icc (-(Q_max : ℤ)) (Q_max : ℤ) :=
        Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg Q_max), Int.natCast_nonneg Q_max⟩
      dsimp [Q_set]; rw [Finset.card_erase_of_mem h0, Int.card_Icc]
      generalize Q_max = qm; omega
    have hq'_mem : ∀ y ∈ Sh, F1Int x y / (e : ℤ) ∈ Q_set := by
      intro y hy
      obtain ⟨hy_fib, hy_lo, hy_hi, hy_cap⟩ := hSh_sub y hy
      obtain ⟨_, _, _, hy_F1, hy_gcd, hy_H⟩ := Finset.mem_filter.mp hy_fib
      have hdvd_q : (e : ℤ) ∣ F1Int x y := by
        rw [← hy_gcd]; exact Int.gcd_dvd_left _ _
      set q' := F1Int x y / (e : ℤ)
      have hq_eq : F1Int x y = (e : ℤ) * q' := (Int.mul_ediv_cancel' hdvd_q).symm
      have hq'_ne : q' ≠ 0 := fun h0 => hy_F1 (by rw [hq_eq, h0, mul_zero])
      have hq_abs : e * q'.natAbs = (F1Int x y).natAbs := by
        rw [hq_eq, Int.natAbs_mul, Int.natAbs_natCast]
      have hq'_0 : q'.natAbs ≤ Q_cap := by
        have : e * q'.natAbs ≤ e * Q_cap := by rw [hq_abs, mul_comm e Q_cap]; exact hy_cap
        exact Nat.le_of_mul_le_mul_left this he_pos
      have hq'_1 : q'.natAbs ≤ (4 * X * Y₀_nat) / e := by
        rw [Nat.le_div_iff_mul_le he_pos, mul_comm, hq_abs]
        unfold F1Int
        calc (x.1 * y.2 - x.2 * y.1).natAbs
            = (x.1 * y.2 + -(x.2 * y.1)).natAbs := by ring_nf
          _ ≤ (x.1 * y.2).natAbs + (-(x.2 * y.1)).natAbs := Int.natAbs_add_le _ _
          _ = x.1.natAbs * y.2.natAbs + x.2.natAbs * y.1.natAbs := by simp [Int.natAbs_mul]
          _ ≤ X * (2 * Y₀_nat) + X * (2 * Y₀_nat) :=
              Nat.add_le_add
                (Nat.mul_le_mul (le_max_left _ _) ((le_max_right _ _).trans hy_hi.le))
                (Nat.mul_le_mul (le_max_right _ _) ((le_max_left _ _).trans hy_hi.le))
          _ = 4 * X * Y₀_nat := by ring
      have hq'_2 : q'.natAbs ≤ B_nat / (X * Z ^ 2 * Y₀_nat) := by
        rw [Nat.le_div_iff_mul_le (by positivity)]
        have hnum : e * chartHeightNat x y z =
            X * MaxNorm2 y * Z * max ((F1Int x y).natAbs * Z) (F2Int x y z).natAbs := by
          rw [← hy_gcd]; exact Nat.mul_div_cancel' (gcd_F1Int_F2Int_dvd_chartHeightNumer x y z)
        have hmul_e : e * (q'.natAbs * (X * Z ^ 2 * Y₀_nat)) ≤ e * B_nat := by
          calc e * (q'.natAbs * (X * Z ^ 2 * Y₀_nat))
              = X * Y₀_nat * Z * ((e * q'.natAbs) * Z) := by ring
            _ = X * Y₀_nat * Z * ((F1Int x y).natAbs * Z) := by rw [hq_abs]
            _ ≤ X * MaxNorm2 y * Z * max ((F1Int x y).natAbs * Z) (F2Int x y z).natAbs :=
                Nat.mul_le_mul
                  (Nat.mul_le_mul_right Z (Nat.mul_le_mul_left X hy_lo))
                  (le_max_left _ _)
            _ = e * chartHeightNat x y z := hnum.symm
            _ ≤ e * B_nat := Nat.mul_le_mul_left e hy_H
        exact Nat.le_of_mul_le_mul_left hmul_e he_pos
      have hq'_le : q'.natAbs ≤ Q_max := le_min hq'_0 (le_min hq'_1 hq'_2)
      exact Finset.mem_erase.mpr ⟨hq'_ne, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let P_max : ℕ := min ((4 * Y₀_nat) / X) ((2 * B_nat) / (a' * X * Y₀_nat * Z))
    have hp_fiber_le : ∀ q' ∈ Q_set,
        (Sh.filter fun y => F1Int x y / (e : ℤ) = q').card ≤ P_max + 1 := by
      intro q' _
      set Fq := Sh.filter fun y => F1Int x y / (e : ℤ) = q'
      have hinj : Set.InjOn (fun y => F1Int y v) (Fq : Set (ℤ × ℤ)) := by
        intro y₁ hy₁ y₂ hy₂ hp_eq
        dsimp only at hp_eq
        have hq₁ : F1Int x y₁ = (e : ℤ) * q' := by
          have hy_fib := (hSh_sub y₁ (Finset.mem_filter.mp hy₁).1).1
          have hdvd : (e : ℤ) ∣ F1Int x y₁ := by
            rw [← (Finset.mem_filter.mp hy_fib).2.2.2.2.1]; exact Int.gcd_dvd_left _ _
          rw [← (Finset.mem_filter.mp hy₁).2]
          exact (Int.mul_ediv_cancel' hdvd).symm
        have hq₂ : F1Int x y₂ = (e : ℤ) * q' := by
          have hy_fib := (hSh_sub y₂ (Finset.mem_filter.mp hy₂).1).1
          have hdvd : (e : ℤ) ∣ F1Int x y₂ := by
            rw [← (Finset.mem_filter.mp hy_fib).2.2.2.2.1]; exact Int.gcd_dvd_left _ _
          rw [← (Finset.mem_filter.mp hy₂).2]
          exact (Int.mul_ediv_cancel' hdvd).symm
        rw [sl2_decomp_eq hv_det y₁, sl2_decomp_eq hv_det y₂, hq₁, hq₂, hp_eq]
      rw [← Finset.card_image_of_injOn hinj]
      refine card_int_finset_of_natAbs_sub_le (Fq.image fun y => F1Int y v) P_max ?_
      intro p₁ hp₁ p₂ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨y₂, hy₂, rfl⟩
      obtain ⟨hy₁_sh, hq₁_div⟩ := Finset.mem_filter.mp hy₁
      obtain ⟨hy₂_sh, hq₂_div⟩ := Finset.mem_filter.mp hy₂
      obtain ⟨hy₁_fib, hy₁_lo, hy₁_hi, _⟩ := hSh_sub y₁ hy₁_sh
      obtain ⟨hy₂_fib, hy₂_lo, hy₂_hi, _⟩ := hSh_sub y₂ hy₂_sh
      have hq₁ : F1Int x y₁ = (e : ℤ) * q' := by
        have hdvd : (e : ℤ) ∣ F1Int x y₁ := by
          rw [← (Finset.mem_filter.mp hy₁_fib).2.2.2.2.1]; exact Int.gcd_dvd_left _ _
        rw [← hq₁_div]; exact (Int.mul_ediv_cancel' hdvd).symm
      have hq₂ : F1Int x y₂ = (e : ℤ) * q' := by
        have hdvd : (e : ℤ) ∣ F1Int x y₂ := by
          rw [← (Finset.mem_filter.mp hy₂_fib).2.2.2.2.1]; exact Int.gcd_dvd_left _ _
        rw [← hq₂_div]; exact (Int.mul_ediv_cancel' hdvd).symm
      refine le_min ?_ ?_
      · rw [Nat.le_div_iff_mul_le hX_pos]
        have hd1 : (F1Int y₁ v - F1Int y₂ v).natAbs * x.1.natAbs ≤ 4 * Y₀_nat := by
          have hid : (F1Int y₁ v - F1Int y₂ v) * x.1 = y₁.1 - y₂.1 := by
            have e1 := congrArg Prod.fst (sl2_decomp_eq hv_det y₁)
            have e2 := congrArg Prod.fst (sl2_decomp_eq hv_det y₂)
            dsimp at e1 e2; rw [hq₁] at e1; rw [hq₂] at e2; linarith
          have habs := congrArg Int.natAbs hid
          rw [Int.natAbs_mul] at habs
          have h1 : y₁.1.natAbs < 2 * Y₀_nat := lt_of_le_of_lt (le_max_left _ _) hy₁_hi
          have h2 : y₂.1.natAbs < 2 * Y₀_nat := lt_of_le_of_lt (le_max_left _ _) hy₂_hi
          omega
        have hd2 : (F1Int y₁ v - F1Int y₂ v).natAbs * x.2.natAbs ≤ 4 * Y₀_nat := by
          have hid : (F1Int y₁ v - F1Int y₂ v) * x.2 = y₁.2 - y₂.2 := by
            have e1 := congrArg Prod.snd (sl2_decomp_eq hv_det y₁)
            have e2 := congrArg Prod.snd (sl2_decomp_eq hv_det y₂)
            dsimp at e1 e2; rw [hq₁] at e1; rw [hq₂] at e2; linarith
          have habs := congrArg Int.natAbs hid
          rw [Int.natAbs_mul] at habs
          have h1 : y₁.2.natAbs < 2 * Y₀_nat := lt_of_le_of_lt (le_max_right _ _) hy₁_hi
          have h2 : y₂.2.natAbs < 2 * Y₀_nat := lt_of_le_of_lt (le_max_right _ _) hy₂_hi
          omega
        change (F1Int y₁ v - F1Int y₂ v).natAbs * max x.1.natAbs x.2.natAbs ≤ 4 * Y₀_nat
        rcases max_choice x.1.natAbs x.2.natAbs with hm | hm <;> rw [hm]
        · exact hd1
        · exact hd2
      · rw [Nat.le_div_iff_mul_le (by positivity)]
        have hF2_bound : ∀ y : ℤ × ℤ, y ∈ yFiberFoldedDiv x z B_nat e →
            Y₀_nat ≤ MaxNorm2 y → X * Y₀_nat * Z * (F2Int x y z).natAbs ≤ e * B_nat := by
          intro y hy_f hy_l
          obtain ⟨_, _, _, _, hy_g, hy_h⟩ := Finset.mem_filter.mp hy_f
          have hnum : e * chartHeightNat x y z =
              X * MaxNorm2 y * Z * max ((F1Int x y).natAbs * Z) (F2Int x y z).natAbs := by
            rw [← hy_g]; exact Nat.mul_div_cancel' (gcd_F1Int_F2Int_dvd_chartHeightNumer x y z)
          calc X * Y₀_nat * Z * (F2Int x y z).natAbs
              ≤ X * MaxNorm2 y * Z * max ((F1Int x y).natAbs * Z) (F2Int x y z).natAbs :=
                Nat.mul_le_mul (Nat.mul_le_mul_right Z (Nat.mul_le_mul_left X hy_l))
                  (le_max_right _ _)
            _ = e * chartHeightNat x y z := hnum.symm
            _ ≤ e * B_nat := Nat.mul_le_mul_left e hy_h
        have hf1 := hF2_bound y₁ hy₁_fib hy₁_lo
        have hf2 := hF2_bound y₂ hy₂_fib hy₂_lo
        have hid_F2 : (F1Int y₁ v - F1Int y₂ v) * sQuad z x =
            F2Int x y₁ z - F2Int x y₂ z := by
          rw [F2Int_sl2_decomp hv_det y₁ z, F2Int_sl2_decomp hv_det y₂ z, hq₁, hq₂]
          ring
        have habs_F2 : (F1Int y₁ v - F1Int y₂ v).natAbs * S ≤
            (F2Int x y₁ z).natAbs + (F2Int x y₂ z).natAbs := by
          have habs := congrArg Int.natAbs hid_F2
          rw [Int.natAbs_mul] at habs
          have habs' : (F1Int y₁ v - F1Int y₂ v).natAbs * S =
              (F2Int x y₁ z - F2Int x y₂ z).natAbs := habs
          calc (F1Int y₁ v - F1Int y₂ v).natAbs * S
              = (F2Int x y₁ z + -(F2Int x y₂ z)).natAbs := by rw [habs', sub_eq_add_neg]
            _ ≤ (F2Int x y₁ z).natAbs + (-(F2Int x y₂ z)).natAbs := Int.natAbs_add_le _ _
            _ = (F2Int x y₁ z).natAbs + (F2Int x y₂ z).natAbs := by simp
        have hmul_e : e * ((F1Int y₁ v - F1Int y₂ v).natAbs * (a' * X * Y₀_nat * Z)) ≤
            e * (2 * B_nat) := by
          calc e * ((F1Int y₁ v - F1Int y₂ v).natAbs * (a' * X * Y₀_nat * Z))
              = X * Y₀_nat * Z * ((F1Int y₁ v - F1Int y₂ v).natAbs * (e * a')) := by ring
            _ = X * Y₀_nat * Z * ((F1Int y₁ v - F1Int y₂ v).natAbs * S) := by rw [ha'_eq]
            _ ≤ X * Y₀_nat * Z * ((F2Int x y₁ z).natAbs + (F2Int x y₂ z).natAbs) :=
                Nat.mul_le_mul_left _ habs_F2
            _ = X * Y₀_nat * Z * (F2Int x y₁ z).natAbs +
                  X * Y₀_nat * Z * (F2Int x y₂ z).natAbs := by ring
            _ ≤ e * B_nat + e * B_nat := Nat.add_le_add hf1 hf2
            _ = e * (2 * B_nat) := by ring
        exact Nat.le_of_mul_le_mul_left hmul_e he_pos
    have hsh_le_nat : Sh.card ≤ (2 * Q_max) * (P_max + 1) := by
      have hsum_eq : Sh.card =
          ∑ q' ∈ Q_set, (Sh.filter fun y => F1Int x y / (e : ℤ) = q').card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext y
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun hy => ⟨F1Int x y / (e : ℤ), hq'_mem y hy, hy, rfl⟩,
            fun ⟨_, _, hy, _⟩ => hy⟩
        · intro q₁ _ q₂ _ hne_q
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro y hy1 hy2
          exact hne_q ((Finset.mem_filter.mp hy1).2.symm.trans (Finset.mem_filter.mp hy2).2)
      rw [hsum_eq, ← hQ_card]
      calc (∑ q' ∈ Q_set, (Sh.filter fun y => F1Int x y / (e : ℤ) = q').card)
          ≤ ∑ _q' ∈ Q_set, (P_max + 1) := Finset.sum_le_sum hp_fiber_le
        _ = Q_set.card * (P_max + 1) := by simp
    have hP1 : ((P_max + 1 : ℕ) : ℝ) ≤ (6 * (Y₀_nat : ℝ)) / (X : ℝ) := by
      have h1 : P_max ≤ (4 * Y₀_nat) / X := min_le_left _ _
      have h2 : P_max * X ≤ 4 * Y₀_nat := (Nat.le_div_iff_mul_le hX_pos).mp h1
      have h3 : (P_max : ℝ) * (X : ℝ) ≤ 4 * (Y₀_nat : ℝ) := by exact_mod_cast h2
      have h4 : (X : ℝ) ≤ 2 * (Y₀_nat : ℝ) := by exact_mod_cast hX_le_2Y₀
      rw [le_div_iff₀ hXr]; push_cast; linarith
    have hP2 : ((P_max + 1 : ℕ) : ℝ) ≤
        (4 * (B_nat : ℝ)) / ((a' : ℝ) * (X : ℝ) * (Y₀_nat : ℝ) * (Z : ℝ)) := by
      have h1 : P_max ≤ (2 * B_nat) / (a' * X * Y₀_nat * Z) := min_le_right _ _
      have h2 : P_max * (a' * X * Y₀_nat * Z) ≤ 2 * B_nat :=
        (Nat.le_div_iff_mul_le (by positivity)).mp h1
      have h3 : (P_max : ℝ) * ((a' : ℝ) * (X : ℝ) * (Y₀_nat : ℝ) * (Z : ℝ)) ≤
          2 * (B_nat : ℝ) := by exact_mod_cast h2
      have h4 : (a' : ℝ) * (X : ℝ) * (Y₀_nat : ℝ) * (Z : ℝ) ≤ 2 * (B_nat : ℝ) := by
        exact_mod_cast ha'_XY₀Z_le
      rw [le_div_iff₀ (by positivity)]; push_cast; linarith
    have hsh_r : (Sh.card : ℝ) ≤ (2 * (Q_max : ℝ)) * ((P_max + 1 : ℕ) : ℝ) := by
      have hc : (Sh.card : ℝ) ≤ (((2 * Q_max) * (P_max + 1) : ℕ) : ℝ) := by
        exact_mod_cast hsh_le_nat
      push_cast at hc ⊢; linarith
    exact hsh_r.trans (mul_le_mul_of_nonneg_left (le_min hP1 hP2) (by positivity))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) (le_min (by positivity) (by positivity))

/-- **Single Dyadic `Y₀`-Shell Bound on `yFiberFoldedDiv`**:
Simultaneous bounds across all three scaling regimes on `Y₀ ≤ MaxNorm2 y < 2 * Y₀`. -/
theorem card_yFiberFoldedDiv_dyadic_le {x z : ℤ × ℤ} {B_nat e Y₀ : ℕ}
    (hx : IsCanon2 x) (hz : IsCanon2 z) (hsx : sQuad z x ≠ 0)
    (he_dvd : e ∣ (sQuad z x).natAbs) (hY₀ : 1 ≤ Y₀) :
    let Sh := (yFiberFoldedDiv x z B_nat e).filter fun y =>
      Y₀ ≤ MaxNorm2 y ∧ MaxNorm2 y < 2 * Y₀
    let a' : ℕ := (sQuad z x).natAbs / e
    (Sh.card : ℝ) ≤ (48 / (e : ℝ)) * (Y₀ : ℝ) ^ 2 ∧
    (Sh.card : ℝ) ≤ (12 * (B_nat : ℝ)) / ((MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) ∧
    (Sh.card : ℝ) ≤
      (8 * (B_nat : ℝ) ^ 2) /
        ((a' : ℝ) * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 3 * (Y₀ : ℝ) ^ 2) := by
  intro Sh a'
  set X := MaxNorm2 x
  set Z := MaxNorm2 z
  have hX_pos : 1 ≤ X := hx.maxNorm2_pos
  have hZ_pos : 1 ≤ Z := hz.maxNorm2_pos
  have hS_pos : 1 ≤ (sQuad z x).natAbs := Int.natAbs_pos.mpr hsx
  have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd hS_pos
  have ha'_pos : 1 ≤ a' := Nat.div_pos (Nat.le_of_dvd hS_pos he_dvd) he_pos
  have hXr : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX_pos
  have hZr : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZ_pos
  have her : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
  have ha'r : (0 : ℝ) < (a' : ℝ) := by exact_mod_cast ha'_pos
  have hY₀r : (0 : ℝ) < (Y₀ : ℝ) := by exact_mod_cast hY₀
  have hcore := card_yFiberFoldedDiv_dyadic_core_le (Q_cap := 4 * X * Y₀)
    hx hz hsx he_dvd hY₀ (Sh := Sh) (by
      intro y hy
      obtain ⟨hy_fib, hy_lo, hy_hi⟩ := Finset.mem_filter.mp hy
      refine ⟨hy_fib, hy_lo, hy_hi, ?_⟩
      calc (F1Int x y).natAbs
          = (x.1 * y.2 + -(x.2 * y.1)).natAbs := by unfold F1Int; ring_nf
        _ ≤ (x.1 * y.2).natAbs + (-(x.2 * y.1)).natAbs := Int.natAbs_add_le _ _
        _ = x.1.natAbs * y.2.natAbs + x.2.natAbs * y.1.natAbs := by simp [Int.natAbs_mul]
        _ ≤ X * (2 * Y₀) + X * (2 * Y₀) :=
            Nat.add_le_add
              (Nat.mul_le_mul (le_max_left _ _) ((le_max_right _ _).trans hy_hi.le))
              (Nat.mul_le_mul (le_max_right _ _) ((le_max_left _ _).trans hy_hi.le))
        _ = (4 * X * Y₀) * 1 := by ring
        _ ≤ (4 * X * Y₀) * e := Nat.mul_le_mul_left _ he_pos)
  dsimp only at hcore
  set Q_max : ℕ := min (4 * X * Y₀) (min ((4 * X * Y₀) / e) (B_nat / (X * Z ^ 2 * Y₀)))
  have hQ1 : (2 * (Q_max : ℝ)) ≤ (8 * (X : ℝ) * (Y₀ : ℝ)) / (e : ℝ) := by
    have h1 : Q_max ≤ (4 * X * Y₀) / e := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : Q_max * e ≤ 4 * X * Y₀ := (Nat.le_div_iff_mul_le he_pos).mp h1
    have h3 : (Q_max : ℝ) * (e : ℝ) ≤ 4 * (X : ℝ) * (Y₀ : ℝ) := by exact_mod_cast h2
    rw [le_div_iff₀ her]; linarith
  have hQ2 : (2 * (Q_max : ℝ)) ≤ (2 * (B_nat : ℝ)) / ((X : ℝ) * (Z : ℝ) ^ 2 * (Y₀ : ℝ)) := by
    have h1 : Q_max ≤ B_nat / (X * Z ^ 2 * Y₀) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : Q_max * (X * Z ^ 2 * Y₀) ≤ B_nat :=
      (Nat.le_div_iff_mul_le (by positivity)).mp h1
    have h3 : (Q_max : ℝ) * ((X : ℝ) * (Z : ℝ) ^ 2 * (Y₀ : ℝ)) ≤ (B_nat : ℝ) := by
      exact_mod_cast h2
    rw [le_div_iff₀ (by positivity)]; linarith
  set P_min : ℝ := min ((6 * (Y₀ : ℝ)) / (X : ℝ))
    ((4 * (B_nat : ℝ)) / ((a' : ℝ) * (X : ℝ) * (Y₀ : ℝ) * (Z : ℝ)))
  have hP_nn : 0 ≤ P_min := le_min (by positivity) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · calc (Sh.card : ℝ) ≤ (2 * (Q_max : ℝ)) * P_min := hcore
      _ ≤ ((8 * (X : ℝ) * (Y₀ : ℝ)) / (e : ℝ)) * ((6 * (Y₀ : ℝ)) / (X : ℝ)) :=
          mul_le_mul hQ1 (min_le_left _ _) hP_nn (by positivity)
      _ = (48 / (e : ℝ)) * (Y₀ : ℝ) ^ 2 := by field_simp [her.ne', hXr.ne']; ring
  · calc (Sh.card : ℝ) ≤ (2 * (Q_max : ℝ)) * P_min := hcore
      _ ≤ ((2 * (B_nat : ℝ)) / ((X : ℝ) * (Z : ℝ) ^ 2 * (Y₀ : ℝ))) *
            ((6 * (Y₀ : ℝ)) / (X : ℝ)) :=
          mul_le_mul hQ2 (min_le_left _ _) hP_nn (by positivity)
      _ = (12 * (B_nat : ℝ)) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2) := by
          field_simp [hXr.ne', hZr.ne', hY₀r.ne']; ring
  · calc (Sh.card : ℝ) ≤ (2 * (Q_max : ℝ)) * P_min := hcore
      _ ≤ ((2 * (B_nat : ℝ)) / ((X : ℝ) * (Z : ℝ) ^ 2 * (Y₀ : ℝ))) *
            ((4 * (B_nat : ℝ)) / ((a' : ℝ) * (X : ℝ) * (Y₀ : ℝ) * (Z : ℝ))) :=
          mul_le_mul hQ2 (min_le_right _ _) hP_nn (by positivity)
      _ = (8 * (B_nat : ℝ) ^ 2) /
            ((a' : ℝ) * (X : ℝ) ^ 2 * (Z : ℝ) ^ 3 * (Y₀ : ℝ) ^ 2) := by
          field_simp [hXr.ne', hZr.ne', ha'r.ne', hY₀r.ne']; ring

/-- **Refined Dyadic `Y₀`-Shell Bound under Small Normalized `F₁` (`|F₁(x, y)| ≤ K_w · e`)**:
Replacing `|q'| ≤ 4 X Y₀ / e` by `|q'| ≤ K_w` saves `(K_w e) / (X Y₀)` when `e ≪ X Y₀ / K_w`. -/
theorem card_yFiberFoldedDiv_dyadic_smallF1_le {x z : ℤ × ℤ} {B_nat e Y₀ K_w : ℕ}
    (hx : IsCanon2 x) (hz : IsCanon2 z) (hsx : sQuad z x ≠ 0)
    (he_dvd : e ∣ (sQuad z x).natAbs) (hY₀ : 1 ≤ Y₀) :
    let Sh := (yFiberFoldedDiv x z B_nat e).filter fun y =>
      Y₀ ≤ MaxNorm2 y ∧ MaxNorm2 y < 2 * Y₀ ∧ (F1Int x y).natAbs ≤ K_w * e
    let a' : ℕ := (sQuad z x).natAbs / e
    (Sh.card : ℝ) ≤ (12 * (K_w : ℝ) * (Y₀ : ℝ)) / (MaxNorm2 x : ℝ) ∧
    (Sh.card : ℝ) ≤
      (8 * (K_w : ℝ) * (B_nat : ℝ)) /
        ((a' : ℝ) * (MaxNorm2 x : ℝ) * (Y₀ : ℝ) * (MaxNorm2 z : ℝ)) := by
  intro Sh a'
  have hcore := card_yFiberFoldedDiv_dyadic_core_le (Q_cap := K_w)
    hx hz hsx he_dvd hY₀ (Sh := Sh) (by
      intro y hy
      obtain ⟨hy_fib, hy_lo, hy_hi, hy_cap⟩ := Finset.mem_filter.mp hy
      exact ⟨hy_fib, hy_lo, hy_hi, hy_cap⟩)
  dsimp only at hcore
  set Q_max : ℕ := min K_w (min ((4 * MaxNorm2 x * Y₀) / e) (B_nat / (MaxNorm2 x * (MaxNorm2 z) ^ 2 * Y₀)))
  have hQ0 : (2 * (Q_max : ℝ)) ≤ 2 * (K_w : ℝ) := by
    have h1 : Q_max ≤ K_w := min_le_left _ _
    have h2 : (Q_max : ℝ) ≤ (K_w : ℝ) := by exact_mod_cast h1
    linarith
  set P_min : ℝ := min ((6 * (Y₀ : ℝ)) / (MaxNorm2 x : ℝ))
    ((4 * (B_nat : ℝ)) / ((a' : ℝ) * (MaxNorm2 x : ℝ) * (Y₀ : ℝ) * (MaxNorm2 z : ℝ)))
  have hP_nn : 0 ≤ P_min := le_min (by positivity) (by positivity)
  refine ⟨?_, ?_⟩
  · calc (Sh.card : ℝ) ≤ (2 * (Q_max : ℝ)) * P_min := hcore
      _ ≤ (2 * (K_w : ℝ)) * ((6 * (Y₀ : ℝ)) / (MaxNorm2 x : ℝ)) :=
          mul_le_mul hQ0 (min_le_left _ _) hP_nn (by positivity)
      _ = (12 * (K_w : ℝ) * (Y₀ : ℝ)) / (MaxNorm2 x : ℝ) := by ring
  · calc (Sh.card : ℝ) ≤ (2 * (Q_max : ℝ)) * P_min := hcore
      _ ≤ (2 * (K_w : ℝ)) *
            ((4 * (B_nat : ℝ)) /
              ((a' : ℝ) * (MaxNorm2 x : ℝ) * (Y₀ : ℝ) * (MaxNorm2 z : ℝ))) :=
          mul_le_mul hQ0 (min_le_right _ _) hP_nn (by positivity)
      _ = (8 * (K_w : ℝ) * (B_nat : ℝ)) /
            ((a' : ℝ) * (MaxNorm2 x : ℝ) * (Y₀ : ℝ) * (MaxNorm2 z : ℝ)) := by ring

/-- **Full Folded Conic Fiber Bound for Fixed `(x, z)`**:
Summing `card_y_fiber_folded_div_le` over all divisors `e ∣ |sQuad z x|` yields
`#(yFiberFolded x z B_nat) ≤ 40 · τ(|sQuad z x|) · (B_nat / (X² Z²)) · (1 + log(max(4 X² Z / |sQuad z x|, 1)))`. -/

theorem card_y_fiber_folded_le {x z : ℤ × ℤ} {B_nat : ℕ}
    (hx : IsCanon2 x) (hz : IsCanon2 z) (hsx : sQuad z x ≠ 0) (hB : 1 ≤ B_nat) :
    ((yFiberFolded x z B_nat).card : ℝ) ≤
      40 * (((sQuad z x).natAbs.divisors.card : ℝ)) *
        ((B_nat : ℝ) / ((MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2)) *
        (1 + Real.log (max ((4 * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ)) /
          ((sQuad z x).natAbs : ℝ)) 1)) := by
  set S := (sQuad z x).natAbs
  have hS_ne : S ≠ 0 := (Int.natAbs_pos.mpr hsx).ne'
  have hpart : (yFiberFolded x z B_nat).card =
      ∑ e ∈ S.divisors, (yFiberFoldedDiv x z B_nat e).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext y
      simp only [yFiberFolded, yFiberFoldedDiv, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨hbox, hcan, hle, hF1, hH⟩
        set e := Int.gcd (F1Int x y) (F2Int x y z)
        have he_dvd : e ∣ S := by
          have hgcd := gcd_F1Int_F2Int_eq_sQuad_left (z := z) hx.1 hcan.1
          change e = Int.gcd (F1Int x y) (sQuad z x) at hgcd
          rw [hgcd]; exact Nat.gcd_dvd_right _ _
        exact ⟨e, Nat.mem_divisors.mpr ⟨he_dvd, hS_ne⟩, hbox, hcan, hle, hF1, rfl, hH⟩
      · rintro ⟨e, _, hbox, hcan, hle, hF1, _, hH⟩
        exact ⟨hbox, hcan, hle, hF1, hH⟩
    · intro e₁ _ e₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro y hy1 hy2
      exact hne ((Finset.mem_filter.mp hy1).2.2.2.2.1.symm.trans
        (Finset.mem_filter.mp hy2).2.2.2.2.1)
  rw [hpart, Nat.cast_sum]
  calc (∑ e ∈ S.divisors, ((yFiberFoldedDiv x z B_nat e).card : ℝ))
      ≤ ∑ _e ∈ S.divisors,
          (40 * ((B_nat : ℝ) / ((MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2)) *
            (1 + Real.log (max ((4 * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ)) / (S : ℝ)) 1))) := by
        refine Finset.sum_le_sum fun e he => ?_
        exact card_y_fiber_folded_div_le hx hz hsx hB (Nat.mem_divisors.mp he).1
    _ = 40 * ((S.divisors.card : ℝ)) *
          ((B_nat : ℝ) / ((MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2)) *
          (1 + Real.log (max ((4 * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ)) / (S : ℝ)) 1)) := by
        simp; ring

private lemma natAbs_cast_real (n : ℤ) : (n.natAbs : ℝ) = |(n : ℝ)| := by
  simp

/-- Sheared integer parallelogram `{ x ∈ ℤ² : |x₀ - α x₁| ≤ W₁ ∧ |x₁| ≤ W₂ }` as a `Finset`. -/
def intShearRect2 (α W₁ W₂ : ℝ) : Finset (ℤ × ℤ) :=
  let M₁ : ℕ := Nat.floor (max W₁ 0 + |α| * max W₂ 0) + 1
  let M₂ : ℕ := Nat.floor (max W₂ 0) + 1
  (intRect2 M₁ M₂).filter fun x =>
    |(x.1 : ℝ) - α * (x.2 : ℝ)| ≤ W₁ ∧ |(x.2 : ℝ)| ≤ W₂

lemma mem_intShearRect2_iff {α W₁ W₂ : ℝ} {x : ℤ × ℤ} :
    x ∈ intShearRect2 α W₁ W₂ ↔
      |(x.1 : ℝ) - α * (x.2 : ℝ)| ≤ W₁ ∧ |(x.2 : ℝ)| ≤ W₂ := by
  dsimp [intShearRect2]
  rw [Finset.mem_filter, mem_intRect2_iff]
  refine ⟨fun h => h.2, fun ⟨h1, h2⟩ => ⟨⟨?_, ?_⟩, h1, h2⟩⟩
  · have hW₁_nn : 0 ≤ W₁ := le_trans (abs_nonneg _) h1
    have hW₂_nn : 0 ≤ W₂ := le_trans (abs_nonneg _) h2
    have habs1 : |(x.1 : ℝ)| ≤ W₁ + |α| * W₂ := by
      calc |(x.1 : ℝ)| = |((x.1 : ℝ) - α * (x.2 : ℝ)) + α * (x.2 : ℝ)| := by ring_nf
        _ ≤ |(x.1 : ℝ) - α * (x.2 : ℝ)| + |α * (x.2 : ℝ)| := abs_add_le _ _
        _ = |(x.1 : ℝ) - α * (x.2 : ℝ)| + |α| * |(x.2 : ℝ)| := by rw [abs_mul]
        _ ≤ W₁ + |α| * W₂ := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg α))
    have hnat1 : (x.1.natAbs : ℝ) ≤ max W₁ 0 + |α| * max W₂ 0 := by
      rw [max_eq_left hW₁_nn, max_eq_left hW₂_nn]
      simpa [natAbs_cast_real] using habs1
    exact le_trans (Nat.le_floor hnat1) (Nat.le_succ _)
  · have hW₂_nn : 0 ≤ W₂ := le_trans (abs_nonneg _) h2
    have hnat2 : (x.2.natAbs : ℝ) ≤ max W₂ 0 := by
      rw [max_eq_left hW₂_nn]
      simpa [natAbs_cast_real] using h2
    exact le_trans (Nat.le_floor hnat2) (Nat.le_succ _)

/-- **Universal `2D` Primitive Sublattice Sheared Parallelogram Bound**:
For any real shear `α : ℝ`, any positive real half-widths `W₁, W₂ > 0`, and any subgroup
`L ⊆ ℤ × ℤ` whose skew-determinants `F1Int u w` are all divisible by `e ≥ 1`,
`L ∩ { x ∈ ℤ² : |x₀ - α x₁| ≤ W₁ ∧ |x₁| ≤ W₂ }` contains at most `(12 * W₁ * W₂) / e + 2`
primitive integer vectors. -/
theorem card_prim_sublattice_shear_le {L : Set (ℤ × ℤ)} {α W₁ W₂ : ℝ} {e : ℕ}
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (he : 1 ≤ e)
    (h0 : (0, 0) ∈ L)
    (hadd : ∀ {u w}, u ∈ L → w ∈ L → (u.1 + w.1, u.2 + w.2) ∈ L)
    (hsub : ∀ {u w}, u ∈ L → w ∈ L → (u.1 - w.1, u.2 - w.2) ∈ L)
    (hdet : ∀ {u w}, u ∈ L → w ∈ L → (e : ℤ) ∣ F1Int u w) :
    (((intShearRect2 α W₁ W₂).filter fun x => x ∈ L ∧ Int.gcd x.1 x.2 = 1).card : ℝ) ≤
      (12 * W₁ * W₂) / (e : ℝ) + 2 := by
  let S := (intShearRect2 α W₁ W₂).filter fun x => x ∈ L ∧ Int.gcd x.1 x.2 = 1
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  by_cases hSne : S.Nonempty
  · let A := (intShearRect2 α W₁ W₂).filter fun w => w ∈ L ∧ w ≠ (0, 0)
    have hAne : A.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hSne
      obtain ⟨hrect, hL, hgcd⟩ := Finset.mem_filter.mp hx₀
      refine ⟨x₀, Finset.mem_filter.mpr ⟨hrect, hL, ?_⟩⟩
      rintro rfl; simp at hgcd
    let N : ℤ × ℤ → ℝ := fun w =>
      max (|(w.1 : ℝ) - α * (w.2 : ℝ)| / W₁) (|(w.2 : ℝ)| / W₂)
    obtain ⟨b₁, hb₁A, hb₁_min⟩ := Finset.exists_min_image A N hAne
    obtain ⟨hb₁_rect, hb₁_L, hb₁_ne⟩ := Finset.mem_filter.mp hb₁A
    obtain ⟨hb₁_1, hb₁_2⟩ := mem_intShearRect2_iff.mp hb₁_rect
    set lam : ℝ := N b₁
    have hlam_pos : 0 < lam := by
      dsimp [lam, N]
      by_cases h2 : b₁.2 ≠ 0
      · have h2r : (b₁.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h2
        exact lt_max_of_lt_right (div_pos (abs_pos.mpr h2r) hW₂)
      · push Not at h2
        have h1 : b₁.1 ≠ 0 := fun h1 => hb₁_ne (Prod.ext h1 h2)
        have h1r : (b₁.1 : ℝ) - α * (b₁.2 : ℝ) ≠ 0 := by
          rw [h2]; simp [Int.cast_ne_zero.mpr h1]
        exact lt_max_of_lt_left (div_pos (abs_pos.mpr h1r) hW₁)
    have hlam_le1 : lam ≤ 1 := by
      dsimp [lam, N]
      exact max_le ((div_le_one hW₁).mpr hb₁_1) ((div_le_one hW₂).mpr hb₁_2)
    have hcol_mult : ∀ u ∈ L, F1Int b₁ u = 0 → ∃ t : ℤ, u = (t * b₁.1, t * b₁.2) := by
      set g := Int.gcd b₁.1 b₁.2
      have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero fun h0 =>
        hb₁_ne (Prod.ext (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h0).1)
          (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h0).2))
      let v₀ : ℤ × ℤ := (b₁.1 / (g : ℤ), b₁.2 / (g : ℤ))
      have hb₁_eq1 : b₁.1 = (g : ℤ) * v₀.1 := (Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm
      have hb₁_eq2 : b₁.2 = (g : ℤ) * v₀.2 := (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm
      have hv₀_gcd : Int.gcd v₀.1 v₀.2 = 1 := by
        have hmul : g * Int.gcd v₀.1 v₀.2 = g * 1 := by
          calc g * Int.gcd v₀.1 v₀.2
              = Int.gcd ((g : ℤ) * v₀.1) ((g : ℤ) * v₀.2) := by
                unfold Int.gcd; simp [Int.natAbs_mul, Nat.gcd_mul_left]
            _ = g * 1 := by rw [← hb₁_eq1, ← hb₁_eq2]; ring
        exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
      let w₀ := bezoutPartner v₀
      have hw₀_det : F1Int v₀ w₀ = 1 := F1Int_bezoutPartner hv₀_gcd
      intro u hu hFu
      have hFv₀ : F1Int v₀ u = 0 := by
        have : (g : ℤ) * F1Int v₀ u = 0 := by
          calc (g : ℤ) * F1Int v₀ u = F1Int b₁ u := by
                unfold F1Int; rw [hb₁_eq1, hb₁_eq2]; ring
            _ = 0 := hFu
        have hg_ne0 : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
        exact (mul_eq_zero.mp this).resolve_left hg_ne0
      set m := F1Int u w₀
      have hu_eq : u = (m * v₀.1, m * v₀.2) := by
        have hsd := sl2_decomp_eq hw₀_det u
        rw [hFv₀, zero_mul, zero_add, zero_mul, zero_add] at hsd
        exact hsd
      set d := Int.gcd (g : ℤ) m
      have hd_dvd_g : d ∣ g := Int.ofNat_dvd.mp (Int.gcd_dvd_left (g : ℤ) m)
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd_g hg_pos
      have hd_le_g : d ≤ g := Nat.le_of_dvd hg_pos hd_dvd_g
      have hbez_d : (d : ℤ) = (g : ℤ) * Int.gcdA (g : ℤ) m + m * Int.gcdB (g : ℤ) m :=
        Int.gcd_eq_gcd_ab (g : ℤ) m
      let z_d : ℤ × ℤ := ((d : ℤ) * v₀.1, (d : ℤ) * v₀.2)
      have hz_d_L : z_d ∈ L := by
        have h1 := int_smul_mem_of_add_sub h0 hadd hsub hb₁_L (Int.gcdA (g : ℤ) m)
        have h2 := int_smul_mem_of_add_sub h0 hadd hsub hu (Int.gcdB (g : ℤ) m)
        have h3 := hadd h1 h2
        have heq_zd : z_d = (((Int.gcdA (g : ℤ) m) * b₁.1) + ((Int.gcdB (g : ℤ) m) * u.1),
            ((Int.gcdA (g : ℤ) m) * b₁.2) + ((Int.gcdB (g : ℤ) m) * u.2)) := by
          dsimp [z_d]; rw [hb₁_eq1, hb₁_eq2, hu_eq]; ext <;> dsimp
          · linear_combination hbez_d * v₀.1
          · linear_combination hbez_d * v₀.2
        rwa [heq_zd]
      have hz_d_ne : z_d ≠ (0, 0) := by
        intro hz0
        have hv0 : v₀ = (0, 0) := by
          have h1 : (d : ℤ) * v₀.1 = 0 := congrArg Prod.fst hz0
          have h2 : (d : ℤ) * v₀.2 = 0 := congrArg Prod.snd hz0
          have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
          exact Prod.ext ((mul_eq_zero.mp h1).resolve_left hd_ne)
            ((mul_eq_zero.mp h2).resolve_left hd_ne)
        rw [hv0] at hv₀_gcd; simp at hv₀_gcd
      have hg_ne_r : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hscale1 : |(z_d.1 : ℝ) - α * (z_d.2 : ℝ)| =
          ((d : ℝ) / (g : ℝ)) * |(b₁.1 : ℝ) - α * (b₁.2 : ℝ)| := by
        have e1 : (z_d.1 : ℝ) - α * (z_d.2 : ℝ) =
            ((d : ℝ) / (g : ℝ)) * ((b₁.1 : ℝ) - α * (b₁.2 : ℝ)) := by
          dsimp [z_d]; rw [hb₁_eq1, hb₁_eq2]; push_cast; field_simp [hg_ne_r]
        rw [e1, abs_mul, abs_of_nonneg (by positivity)]
      have hscale2 : |(z_d.2 : ℝ)| = ((d : ℝ) / (g : ℝ)) * |(b₁.2 : ℝ)| := by
        have e2 : (z_d.2 : ℝ) = ((d : ℝ) / (g : ℝ)) * (b₁.2 : ℝ) := by
          dsimp [z_d]; rw [hb₁_eq2]; push_cast; field_simp [hg_ne_r]
        rw [e2, abs_mul, abs_of_nonneg (by positivity)]
      have hdg_le1 : (d : ℝ) / (g : ℝ) ≤ 1 :=
        (div_le_one (by exact_mod_cast hg_pos)).mpr (by exact_mod_cast hd_le_g)
      have hz_d_rect : z_d ∈ intShearRect2 α W₁ W₂ := by
        rw [mem_intShearRect2_iff]
        refine ⟨?_, ?_⟩
        · rw [hscale1]
          calc ((d : ℝ) / (g : ℝ)) * |(b₁.1 : ℝ) - α * (b₁.2 : ℝ)|
              ≤ 1 * W₁ := mul_le_mul hdg_le1 hb₁_1 (abs_nonneg _) zero_le_one
            _ = W₁ := one_mul W₁
        · rw [hscale2]
          calc ((d : ℝ) / (g : ℝ)) * |(b₁.2 : ℝ)|
              ≤ 1 * W₂ := mul_le_mul hdg_le1 hb₁_2 (abs_nonneg _) zero_le_one
            _ = W₂ := one_mul W₂
      have hz_d_A : z_d ∈ A := Finset.mem_filter.mpr ⟨hz_d_rect, hz_d_L, hz_d_ne⟩
      have hN_scale : N z_d = ((d : ℝ) / (g : ℝ)) * lam := by
        dsimp [lam, N]
        rw [hscale1, hscale2, mul_div_assoc, mul_div_assoc,
          ← mul_max_of_nonneg _ _ (by positivity)]
      have hmin := hb₁_min z_d hz_d_A
      change lam ≤ N z_d at hmin
      rw [hN_scale] at hmin
      have hd_ge_g : (1 : ℝ) ≤ (d : ℝ) / (g : ℝ) := (le_mul_iff_one_le_left hlam_pos).mp hmin
      have hg_le_d : g ≤ d := by
        have hgr : (g : ℝ) ≤ (d : ℝ) := (one_le_div (by exact_mod_cast hg_pos)).mp hd_ge_g
        exact_mod_cast hgr
      have hd_eq_g : d = g := le_antisymm hd_le_g hg_le_d
      have hg_dvd_m : (g : ℤ) ∣ m := by rw [← hd_eq_g]; exact Int.gcd_dvd_right (g : ℤ) m
      obtain ⟨t, ht⟩ := hg_dvd_m
      refine ⟨t, ?_⟩
      rw [hu_eq, ht, hb₁_eq1, hb₁_eq2]
      ext <;> dsimp <;> ring
    let S₀ := S.filter fun x => F1Int b₁ x = 0
    let S₁ := S.filter fun x => F1Int b₁ x ≠ 0
    have hS_part : S.card = S₀.card + S₁.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x
        simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hx
          by_cases h : F1Int b₁ x = 0
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · rw [Finset.disjoint_left]; intro x hx0 hx1
        exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx0).2
    have hS₀_le : S₀.card ≤ 2 := by
      by_cases h0ne : S₀.Nonempty
      · obtain ⟨x₀, hx₀⟩ := h0ne
        obtain ⟨hx₀S, hx₀_col⟩ := Finset.mem_filter.mp hx₀
        have hx₀_gcd : Int.gcd x₀.1 x₀.2 = 1 := (Finset.mem_filter.mp hx₀S).2.2
        obtain ⟨t₀, ht₀⟩ := hcol_mult x₀ (Finset.mem_filter.mp hx₀S).2.1 hx₀_col
        have hsub0 : S₀ ⊆ ({x₀, (-x₀.1, -x₀.2)} : Finset (ℤ × ℤ)) := by
          intro y hy
          obtain ⟨hyS, hy_col⟩ := Finset.mem_filter.mp hy
          have hy_gcd : Int.gcd y.1 y.2 = 1 := (Finset.mem_filter.mp hyS).2.2
          obtain ⟨t₁, ht₁⟩ := hcol_mult y (Finset.mem_filter.mp hyS).2.1 hy_col
          have hxy_col : F1Int x₀ y = 0 := by rw [ht₀, ht₁]; unfold F1Int; dsimp; ring
          rcases prim_collinear_eq_or_neg hx₀_gcd hy_gcd hxy_col with rfl | rfl <;> simp
        exact (Finset.card_le_card hsub0).trans (Finset.card_insert_le _ _)
      · rw [Finset.not_nonempty_iff_eq_empty.mp h0ne, Finset.card_empty]; norm_num
    let K_max : ℕ := Nat.floor ((2 * lam * W₁ * W₂) / (e : ℝ))
    let K_set : Finset ℤ := (Finset.Icc (-(K_max : ℤ)) (K_max : ℤ)).erase 0
    have hK_set_card : (K_set.card : ℝ) ≤ (4 * lam * W₁ * W₂) / (e : ℝ) := by
      have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(K_max : ℤ)) (K_max : ℤ) :=
        Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg K_max), Int.natCast_nonneg K_max⟩
      have hcard : K_set.card = 2 * K_max := by
        dsimp [K_set]; rw [Finset.card_erase_of_mem h0_mem, Int.card_Icc]
        generalize K_max = km; omega
      have hfl : ((K_max : ℕ) : ℝ) ≤ (2 * lam * W₁ * W₂) / (e : ℝ) :=
        Nat.floor_le (by positivity)
      rw [hcard, Nat.cast_mul, Nat.cast_ofNat]
      exact le_trans (mul_le_mul_of_nonneg_left hfl (by norm_num)) (by ring_nf; exact le_rfl)
    have hk_mem : ∀ x ∈ S₁, F1Int b₁ x / (e : ℤ) ∈ K_set := by
      intro x hx
      obtain ⟨hxS, hFne⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx_rect, hx_L, _⟩ := Finset.mem_filter.mp hxS
      obtain ⟨hx_1, hx_2⟩ := mem_intShearRect2_iff.mp hx_rect
      have hdvd : (e : ℤ) ∣ F1Int b₁ x := hdet hb₁_L hx_L
      set k := F1Int b₁ x / (e : ℤ)
      have hFk : F1Int b₁ x = (e : ℤ) * k := (Int.mul_ediv_cancel' hdvd).symm
      have hk_ne : k ≠ 0 := fun hk0 => hFne (by rw [hFk, hk0, mul_zero])
      have hb₁_1_le : |(b₁.1 : ℝ) - α * (b₁.2 : ℝ)| ≤ lam * W₁ := by
        have : |(b₁.1 : ℝ) - α * (b₁.2 : ℝ)| / W₁ ≤ lam := le_max_left _ _
        rwa [div_le_iff₀ hW₁] at this
      have hb₁_2_le : |(b₁.2 : ℝ)| ≤ lam * W₂ := by
        have : |(b₁.2 : ℝ)| / W₂ ≤ lam := le_max_right _ _
        rwa [div_le_iff₀ hW₂] at this
      have hF_abs_le : ((F1Int b₁ x).natAbs : ℝ) ≤ 2 * lam * W₁ * W₂ := by
        have hid : (F1Int b₁ x : ℝ) =
            ((b₁.1 : ℝ) - α * (b₁.2 : ℝ)) * (x.2 : ℝ) -
              (b₁.2 : ℝ) * ((x.1 : ℝ) - α * (x.2 : ℝ)) := by
          unfold F1Int; push_cast; ring
        calc ((F1Int b₁ x).natAbs : ℝ) = |(F1Int b₁ x : ℝ)| := by simp
          _ ≤ |((b₁.1 : ℝ) - α * (b₁.2 : ℝ)) * (x.2 : ℝ)| +
                |(b₁.2 : ℝ) * ((x.1 : ℝ) - α * (x.2 : ℝ))| := by
              rw [hid]; exact abs_sub _ _
          _ = |(b₁.1 : ℝ) - α * (b₁.2 : ℝ)| * |(x.2 : ℝ)| +
                |(b₁.2 : ℝ)| * |(x.1 : ℝ) - α * (x.2 : ℝ)| := by
              rw [abs_mul, abs_mul]
          _ ≤ (lam * W₁) * W₂ + (lam * W₂) * W₁ :=
              add_le_add (mul_le_mul hb₁_1_le hx_2 (abs_nonneg _) (by positivity))
                (mul_le_mul hb₁_2_le hx_1 (abs_nonneg _) (by positivity))
          _ = 2 * lam * W₁ * W₂ := by ring
      have hk_abs_le : k.natAbs ≤ K_max := by
        apply Nat.le_floor
        rw [le_div_iff₀ he_pos]
        have : ((F1Int b₁ x).natAbs : ℝ) = (e : ℝ) * (k.natAbs : ℝ) := by
          have : (F1Int b₁ x).natAbs = e * k.natAbs := by
            rw [hFk, Int.natAbs_mul, Int.natAbs_natCast]
          exact_mod_cast this
        linarith
      exact Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let T_max : ℕ := Nat.floor (2 / lam)
    have hfiber_le : ∀ k ∈ K_set,
        (S₁.filter fun x => F1Int b₁ x / (e : ℤ) = k).card ≤ T_max + 1 := by
      intro k _
      set Fk := S₁.filter fun x => F1Int b₁ x / (e : ℤ) = k
      by_cases hFk_ne : Fk.Nonempty
      · obtain ⟨x₀, hx₀Fk⟩ := hFk_ne
        have hx₀_L := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₀Fk).1).1).2.1
        have hx₀_F : F1Int b₁ x₀ = (e : ℤ) * k := by
          rw [← (Finset.mem_filter.mp hx₀Fk).2]
          exact (Int.mul_ediv_cancel' (hdet hb₁_L hx₀_L)).symm
        have hex_t : ∀ x ∈ Fk, ∃ t : ℤ, x = (x₀.1 + t * b₁.1, x₀.2 + t * b₁.2) := by
          intro x hxFk
          have hx_L := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxFk).1).1).2.1
          have hx_F : F1Int b₁ x = (e : ℤ) * k := by
            rw [← (Finset.mem_filter.mp hxFk).2]
            exact (Int.mul_ediv_cancel' (hdet hb₁_L hx_L)).symm
          have hdiff_L : (x.1 - x₀.1, x.2 - x₀.2) ∈ L := hsub hx_L hx₀_L
          have hdiff_col : F1Int b₁ (x.1 - x₀.1, x.2 - x₀.2) = 0 := by
            have : F1Int b₁ (x.1 - x₀.1, x.2 - x₀.2) = F1Int b₁ x - F1Int b₁ x₀ := by
              unfold F1Int; dsimp; ring
            rw [this, hx_F, hx₀_F, sub_self]
          obtain ⟨t, ht⟩ := hcol_mult _ hdiff_L hdiff_col
          refine ⟨t, Prod.ext ?_ ?_⟩
          · have := congrArg Prod.fst ht; dsimp at this ⊢; linarith
          · have := congrArg Prod.snd ht; dsimp at this ⊢; linarith
        let tFun : (ℤ × ℤ) → ℤ := fun x =>
          if h : x ∈ Fk then (hex_t x h).choose else 0
        have ht_spec : ∀ x ∈ Fk, x = (x₀.1 + tFun x * b₁.1, x₀.2 + tFun x * b₁.2) := by
          intro x hx; simp only [tFun, hx, ↓reduceDIte]; exact (hex_t x hx).choose_spec
        have ht_inj : Set.InjOn tFun (Fk : Set (ℤ × ℤ)) := by
          intro x₁ hx₁ x₂ hx₂ heq
          rw [ht_spec x₁ hx₁, ht_spec x₂ hx₂, heq]
        rw [← Finset.card_image_of_injOn ht_inj]
        refine card_int_finset_of_natAbs_sub_le (Fk.image tFun) T_max ?_
        intro t₁ ht₁ t₂ ht₂
        rcases Finset.mem_image.mp ht₁ with ⟨x₁, hx₁, rfl⟩
        rcases Finset.mem_image.mp ht₂ with ⟨x₂, hx₂, rfl⟩
        have h1 := ht_spec x₁ hx₁
        have h2 := ht_spec x₂ hx₂
        obtain ⟨hx₁_1, hx₁_2⟩ := mem_intShearRect2_iff.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).1).1
        obtain ⟨hx₂_1, hx₂_2⟩ := mem_intShearRect2_iff.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).1).1
        apply Nat.le_floor
        rw [le_div_iff₀ hlam_pos]
        have hd1_r : ((tFun x₁ - tFun x₂).natAbs : ℝ) *
            (|(b₁.1 : ℝ) - α * (b₁.2 : ℝ)| / W₁) ≤ 2 := by
          rw [← mul_div_assoc, div_le_iff₀ hW₁]
          have hid : ((tFun x₁ - tFun x₂ : ℤ) : ℝ) * ((b₁.1 : ℝ) - α * (b₁.2 : ℝ)) =
              ((x₁.1 : ℝ) - α * (x₁.2 : ℝ)) - ((x₂.1 : ℝ) - α * (x₂.2 : ℝ)) := by
            have e1 := congrArg Prod.fst h1; have e2 := congrArg Prod.fst h2
            have f1 := congrArg Prod.snd h1; have f2 := congrArg Prod.snd h2
            dsimp at e1 e2 f1 f2
            rw [e1, e2, f1, f2]; push_cast; ring
          calc ((tFun x₁ - tFun x₂).natAbs : ℝ) * |(b₁.1 : ℝ) - α * (b₁.2 : ℝ)|
              = |((tFun x₁ - tFun x₂ : ℤ) : ℝ) * ((b₁.1 : ℝ) - α * (b₁.2 : ℝ))| := by
                rw [abs_mul, natAbs_cast_real]
            _ ≤ |(x₁.1 : ℝ) - α * (x₁.2 : ℝ)| + |(x₂.1 : ℝ) - α * (x₂.2 : ℝ)| := by
                rw [hid]; exact abs_sub _ _
            _ ≤ W₁ + W₁ := add_le_add hx₁_1 hx₂_1
            _ = 2 * W₁ := by ring
        have hd2_r : ((tFun x₁ - tFun x₂).natAbs : ℝ) * (|(b₁.2 : ℝ)| / W₂) ≤ 2 := by
          rw [← mul_div_assoc, div_le_iff₀ hW₂]
          have hid : ((tFun x₁ - tFun x₂ : ℤ) : ℝ) * (b₁.2 : ℝ) =
              (x₁.2 : ℝ) - (x₂.2 : ℝ) := by
            have f1 := congrArg Prod.snd h1; have f2 := congrArg Prod.snd h2
            dsimp at f1 f2; rw [f1, f2]; push_cast; ring
          calc ((tFun x₁ - tFun x₂).natAbs : ℝ) * |(b₁.2 : ℝ)|
              = |((tFun x₁ - tFun x₂ : ℤ) : ℝ) * (b₁.2 : ℝ)| := by
                rw [abs_mul, natAbs_cast_real]
            _ ≤ |(x₁.2 : ℝ)| + |(x₂.2 : ℝ)| := by rw [hid]; exact abs_sub _ _
            _ ≤ W₂ + W₂ := add_le_add hx₁_2 hx₂_2
            _ = 2 * W₂ := by ring
        dsimp [lam, N]
        rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]
        exact max_le hd1_r hd2_r
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFk_ne, Finset.card_empty]
        exact Nat.zero_le _
    have hS₁_part : S₁.card = ∑ k ∈ K_set, (S₁.filter fun x => F1Int b₁ x / (e : ℤ) = k).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hx => ⟨F1Int b₁ x / (e : ℤ), hk_mem x hx, hx, rfl⟩,
          fun ⟨_, _, hx, _⟩ => hx⟩
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    have hS₁_le_r : (S₁.card : ℝ) ≤ (12 * W₁ * W₂) / (e : ℝ) := by
      have hstep1 : S₁.card ≤ K_set.card * (T_max + 1) := by
        rw [hS₁_part]
        calc (∑ k ∈ K_set, (S₁.filter fun x => F1Int b₁ x / (e : ℤ) = k).card)
            ≤ ∑ _k ∈ K_set, (T_max + 1) := Finset.sum_le_sum hfiber_le
          _ = K_set.card * (T_max + 1) := by simp
      have hT_le : ((T_max + 1 : ℕ) : ℝ) ≤ 3 / lam := by
        have hfl : ((T_max : ℕ) : ℝ) ≤ 2 / lam := Nat.floor_le (by positivity)
        have hone : (1 : ℝ) ≤ 1 / lam := (one_le_div hlam_pos).mpr hlam_le1
        rw [Nat.cast_add, Nat.cast_one]
        calc ((T_max : ℕ) : ℝ) + 1 ≤ 2 / lam + 1 / lam := add_le_add hfl hone
          _ = 3 / lam := by ring
      calc (S₁.card : ℝ)
          ≤ (K_set.card : ℝ) * ((T_max + 1 : ℕ) : ℝ) := by exact_mod_cast hstep1
        _ ≤ ((4 * lam * W₁ * W₂) / (e : ℝ)) * (3 / lam) :=
            mul_le_mul hK_set_card hT_le (by positivity) (by positivity)
        _ = (12 * W₁ * W₂) / (e : ℝ) := by field_simp [he_pos.ne', hlam_pos.ne']; ring
    calc (S.card : ℝ) = (S₀.card : ℝ) + (S₁.card : ℝ) := by exact_mod_cast hS_part
      _ ≤ 2 + (12 * W₁ * W₂) / (e : ℝ) := add_le_add (by exact_mod_cast hS₀_le) hS₁_le_r
      _ = (12 * W₁ * W₂) / (e : ℝ) + 2 := by ring
  · change (S.card : ℝ) ≤ (12 * W₁ * W₂) / (e : ℝ) + 2
    rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty, Nat.cast_zero]
    positivity

end TruthMines.FanoThreefold43Manin
end
