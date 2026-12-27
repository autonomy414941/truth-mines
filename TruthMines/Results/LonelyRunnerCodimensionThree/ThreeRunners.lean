module

public import TruthMines.Results.LonelyRunnerSpectralGap.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.GCD.BigOperators

set_option autoImplicit false

/-!
# Three-Speed Lonely Runner Theorem and Torus-Distance Arithmetic Helpers

Self-contained kernel-checked proof of the Betke–Wills / Cusick three-runner theorem (`LRC(3)`)
in the repeated-speed form needed by subtorus coalescing: for every `m : ℕ` and every tuple
`v : Fin m → ℤ` of nonzero integers taking at most `3` distinct absolute values, there exists
`t : ℝ` such that `1 / 4 ≤ distInt (t * v i)` for all `i : Fin m`.

We also establish exact periodicity, symmetry, half-shift duality
(`distInt (x - 1 / 2) = 1 / 2 - distInt x`), and modular fraction bounds for `distInt`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionThree

open TruthMines.LonelyRunnerSpectralGap

/-! ### Periodicity, symmetry, half-shift duality, and modular fraction bounds for `distInt` -/

lemma distInt_add_int (x : ℝ) (z : ℤ) : distInt (x + (z : ℝ)) = distInt x := by
  apply le_antisymm
  · rw [le_distInt_iff_forall_int]
    intro w
    have h := distInt_le_abs_sub_int (x + (z : ℝ)) (w + z)
    have heq : |(x + (z : ℝ)) - ((w + z : ℤ) : ℝ)| = |x - (w : ℝ)| := by
      push_cast; ring_nf
    rwa [heq] at h
  · rw [le_distInt_iff_forall_int]
    intro w
    have h := distInt_le_abs_sub_int x (w - z)
    have heq : |x - ((w - z : ℤ) : ℝ)| = |(x + (z : ℝ)) - (w : ℝ)| := by
      push_cast; ring_nf
    rwa [heq] at h

lemma distInt_sub_int (x : ℝ) (z : ℤ) : distInt (x - (z : ℝ)) = distInt x := by
  have heq : x - (z : ℝ) = x + ((-z : ℤ) : ℝ) := by push_cast; ring
  rw [heq, distInt_add_int]

lemma distInt_int_cast (z : ℤ) : distInt (z : ℝ) = 0 := by
  have heq : (z : ℝ) = 0 + (z : ℝ) := by ring
  rw [heq, distInt_add_int]
  unfold distInt
  rw [Int.fract_zero]
  norm_num

lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · rw [le_distInt_iff_forall_int]
    intro z
    have h := distInt_le_abs_sub_int (-x) (-z)
    have heq : |-x - ((-z : ℤ) : ℝ)| = |x - (z : ℝ)| := by
      push_cast
      rw [← abs_neg]
      ring_nf
    rwa [heq] at h
  · rw [le_distInt_iff_forall_int]
    intro z
    have h := distInt_le_abs_sub_int x (-z)
    have heq : |x - ((-z : ℤ) : ℝ)| = |-x - (z : ℝ)| := by
      push_cast
      rw [← abs_neg]
      ring_nf
    rwa [heq] at h

lemma distInt_sub_half (x : ℝ) : distInt (x - 1 / 2) = 1 / 2 - distInt x := by
  have hper : distInt (x - 1 / 2) = distInt (Int.fract x - 1 / 2) := by
    have heq : x - 1 / 2 = (Int.fract x - 1 / 2) + (⌊x⌋ : ℝ) := by
      linarith [Int.floor_add_fract x]
    rw [heq, distInt_add_int]
  rw [hper]
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  by_cases hlt : Int.fract x < 1 / 2
  · have hdx : distInt x = Int.fract x := min_eq_left (by linarith)
    have hsh : distInt (Int.fract x - 1 / 2) = distInt (Int.fract x + 1 / 2) := by
      have heq : Int.fract x - 1 / 2 = (Int.fract x + 1 / 2) - ((1 : ℤ) : ℝ) := by
        push_cast; ring
      rw [heq, distInt_sub_int]
    rw [hsh, hdx]
    unfold distInt
    have hfr : Int.fract (Int.fract x + 1 / 2) = Int.fract x + 1 / 2 :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by push_cast; ring⟩⟩
    rw [hfr, min_eq_right (by linarith)]
    ring
  · have hge : 1 / 2 ≤ Int.fract x := not_lt.mp hlt
    have hdx : distInt x = 1 - Int.fract x := min_eq_right (by linarith)
    rw [hdx]
    unfold distInt
    have hfr : Int.fract (Int.fract x - 1 / 2) = Int.fract x - 1 / 2 :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by push_cast; ring⟩⟩
    rw [hfr, min_eq_left (by linarith)]
    ring

lemma distInt_add_half (x : ℝ) : distInt (x + 1 / 2) = 1 / 2 - distInt x := by
  have heq : x + 1 / 2 = (x - 1 / 2) + ((1 : ℤ) : ℝ) := by push_cast; ring
  rw [heq, distInt_add_int, distInt_sub_half]

lemma distInt_pos_iff_not_int (x : ℝ) : 0 < distInt x ↔ ¬ ∃ z : ℤ, x = (z : ℝ) := by
  constructor
  · rintro hpos ⟨z, rfl⟩
    rw [distInt_int_cast] at hpos
    exact lt_irrefl 0 hpos
  · intro hnot
    have hf_pos : 0 < Int.fract x := by
      rcases lt_or_eq_of_le (Int.fract_nonneg x) with h | h
      · exact h
      · exfalso
        apply hnot
        refine ⟨⌊x⌋, ?_⟩
        linarith [Int.floor_add_fract x, h]
    unfold distInt
    exact lt_min hf_pos (by linarith [Int.fract_lt_one x])

/-- Exact modular criterion for `c / d ≤ distInt (a / q)`: if `r = a % q` satisfies
`c * q ≤ d * r` and `d * r ≤ (d - c) * q`, then `c / d ≤ distInt (a / q)`. -/
lemma div_le_distInt_div_of_emod {a q c d : ℤ} (hq : 0 < q) (hd : 0 < d)
    (hlo : c * q ≤ d * (a % q)) (hhi : d * (a % q) ≤ (d - c) * q) :
    (c : ℝ) / (d : ℝ) ≤ distInt ((a : ℝ) / (q : ℝ)) := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdecomp : (a : ℝ) / (q : ℝ) = ((a % q : ℤ) : ℝ) / (q : ℝ) + ((a / q : ℤ) : ℝ) := by
    have hdiv : q * (a / q) + a % q = a := Int.mul_ediv_add_emod a q
    have hdivR : (q : ℝ) * ((a / q : ℤ) : ℝ) + ((a % q : ℤ) : ℝ) = (a : ℝ) := by
      exact_mod_cast hdiv
    field_simp [ne_of_gt hqr]
    linarith
  rw [hdecomp, distInt_add_int]
  have hr0 : 0 ≤ a % q := Int.emod_nonneg a (ne_of_gt hq)
  have hr1 : a % q < q := Int.emod_lt_of_pos a hq
  have hfr : Int.fract (((a % q : ℤ) : ℝ) / (q : ℝ)) = ((a % q : ℤ) : ℝ) / (q : ℝ) := by
    rw [Int.fract_eq_iff]
    refine ⟨div_nonneg (by exact_mod_cast hr0) (le_of_lt hqr), ?_, ⟨0, by push_cast; ring⟩⟩
    rw [div_lt_one hqr]
    exact_mod_cast hr1
  unfold distInt
  rw [hfr]
  have hloR : (c : ℝ) * (q : ℝ) ≤ (d : ℝ) * ((a % q : ℤ) : ℝ) := by exact_mod_cast hlo
  have hhiR : (d : ℝ) * ((a % q : ℤ) : ℝ) ≤ ((d - c : ℤ) : ℝ) * (q : ℝ) := by exact_mod_cast hhi
  push_cast at hhiR
  apply le_min
  · rw [div_le_div_iff₀ hdr hqr]
    linarith
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    have hsub : 1 - (c : ℝ) / (d : ℝ) = ((d : ℝ) - (c : ℝ)) / (d : ℝ) := by
      field_simp [ne_of_gt hdr]
    rw [hsub, div_le_div_iff₀ hqr hdr]
    linarith

lemma quarter_le_distInt_div_of_emod {a q : ℤ} (hq : 0 < q)
    (hlo : q ≤ 4 * (a % q)) (hhi : 4 * (a % q) ≤ 3 * q) :
    (1 / 4 : ℝ) ≤ distInt ((a : ℝ) / (q : ℝ)) := by
  have h := div_le_distInt_div_of_emod (a := a) (q := q) (c := 1) (d := 4)
    hq (by omega) (by linarith) (by linarith)
  norm_num at h
  exact h

lemma quarter_le_distInt_nat_div {a q : ℕ} (hq : 0 < q)
    (hlo : q ≤ 4 * (a % q)) (hhi : 4 * (a % q) ≤ 3 * q) :
    (1 / 4 : ℝ) ≤ distInt ((a : ℝ) / (q : ℝ)) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hmod : ((a : ℤ) % (q : ℤ)) = ((a % q : ℕ) : ℤ) := by omega
  have h := quarter_le_distInt_div_of_emod (a := (a : ℤ)) (q := (q : ℤ)) hqZ
    (by rw [hmod]; exact_mod_cast hlo) (by rw [hmod]; exact_mod_cast hhi)
  simpa using h

lemma distInt_odd_div_two {a : ℤ} (ha : a % 2 = 1) :
    distInt ((a : ℝ) / 2) = 1 / 2 := by
  apply le_antisymm (distInt_le_half _)
  have heq : ((a : ℝ) / 2) = (a : ℝ) / ((2 : ℤ) : ℝ) := by norm_num
  rw [heq]
  have h := div_le_distInt_div_of_emod (a := a) (q := 2) (c := 1) (d := 2)
    (by omega) (by omega) (by omega) (by omega)
  norm_num at h
  exact h

/-! ### Coprime residue traversal, `LRC(2)`, and `LRC(3)` -/

private lemma coprime_self_add {a b : ℕ} (h : Nat.Coprime a b) : Nat.Coprime a (a + b) := by
  rw [Nat.coprime_iff_gcd_eq_one] at h ⊢
  apply Nat.dvd_one.mp
  rw [← h]
  apply Nat.dvd_gcd (Nat.gcd_dvd_left a (a + b))
  have hd1 : Nat.gcd a (a + b) ∣ a := Nat.gcd_dvd_left a (a + b)
  have hd2 : Nat.gcd a (a + b) ∣ a + b := Nat.gcd_dvd_right a (a + b)
  have hdsub : Nat.gcd a (a + b) ∣ (a + b) - a := Nat.dvd_sub hd2 hd1
  simpa using hdsub

private lemma coprime_of_mul_mod_eq_one {u v S : ℕ} (h : (u * v) % S = 1) :
    Nat.Coprime v S := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  let d := Nat.gcd v S
  have hd_v : d ∣ v := Nat.gcd_dvd_left v S
  have hd_S : d ∣ S := Nat.gcd_dvd_right v S
  have hd_uv : d ∣ u * v := dvd_mul_of_dvd_right hd_v u
  have hdiv : S * ((u * v) / S) + (u * v) % S = u * v := Nat.div_add_mod (u * v) S
  have hd_mod : d ∣ (u * v) % S := by
    have hsub : (u * v) % S = u * v - S * ((u * v) / S) := by omega
    rw [hsub]
    exact Nat.dvd_sub hd_uv (dvd_mul_of_dvd_left hd_S _)
  rwa [h] at hd_mod

/-- Along any block of `M` consecutive naturals `[x₀, x₀ + M)`, multiplying by an `a` coprime to
`M` hits every residue `r < M` modulo `M`. -/
lemma exists_mem_Ico_mul_mod_eq {a M x₀ r : ℕ} (hM : 0 < M) (hcop : Nat.Coprime a M)
    (hr : r < M) :
    ∃ j : ℕ, x₀ ≤ j ∧ j < x₀ + M ∧ (a * j) % M = r := by
  have : NeZero M := ⟨ne_of_gt hM⟩
  let f : Fin M → ZMod M := fun i ↦ ((a * (x₀ + i.1) : ℕ) : ZMod M)
  have hinj : Function.Injective f := by
    intro i₁ i₂ hfi
    have hu : IsUnit ((a : ℕ) : ZMod M) := (ZMod.isUnit_iff_coprime a M).mpr hcop
    have hmul : ((a : ℕ) : ZMod M) * (((x₀ + i₁.1 : ℕ) : ZMod M)) =
        ((a : ℕ) : ZMod M) * (((x₀ + i₂.1 : ℕ) : ZMod M)) := by
      simpa [f, Nat.cast_mul] using hfi
    have hadd : (((x₀ + i₁.1 : ℕ) : ZMod M)) = (((x₀ + i₂.1 : ℕ) : ZMod M)) :=
      hu.mul_left_cancel hmul
    have hi : ((i₁.1 : ℕ) : ZMod M) = ((i₂.1 : ℕ) : ZMod M) := by
      push_cast at hadd
      exact add_left_cancel hadd
    have hval : i₁.1 % M = i₂.1 % M := by
      simpa [ZMod.val_natCast] using congrArg ZMod.val hi
    rw [Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at hval
    exact Fin.ext hval
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩).2
  rcases hsurj ((r : ℕ) : ZMod M) with ⟨i, hi⟩
  refine ⟨x₀ + i.1, Nat.le_add_right x₀ i.1, Nat.add_lt_add_left i.2 x₀, ?_⟩
  have hval : ((a * (x₀ + i.1) : ℕ) : ZMod M).val = ((r : ℕ) : ZMod M).val :=
    congrArg ZMod.val hi
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr] at hval

/-- Two-runner theorem (`LRC(2)`): for any two positive naturals `a, b > 0`, there exists `t : ℝ`
with `1 / 3 ≤ distInt (t * a)` and `1 / 3 ≤ distInt (t * b)`. -/
lemma lonely_runner_two_nat {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ t : ℝ, (1 / 3 : ℝ) ≤ distInt (t * (a : ℝ)) ∧ (1 / 3 : ℝ) ≤ distInt (t * (b : ℝ)) := by
  by_cases hab : a = b
  · subst hab
    refine ⟨1 / (2 * (a : ℝ)), ?_, ?_⟩
    all_goals
      have haR : (a : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt ha)
      have heq : 1 / (2 * (a : ℝ)) * (a : ℝ) = ((1 : ℤ) : ℝ) / 2 := by field_simp [haR]; norm_num
      rw [heq, distInt_odd_div_two (by decide)]
      norm_num
  · let g := Nat.gcd a b
    have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
    let a' := a / g
    let b' := b / g
    have ha_eq : a = g * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
    have hb_eq : b = g * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
    have ha' : 0 < a' := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg
    have hb' : 0 < b' := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg
    have hne' : a' ≠ b' := fun h ↦ hab (by rw [ha_eq, hb_eq, h])
    have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg
    let S := a' + b'
    have hS : 3 ≤ S := by dsimp [S]; omega
    have hcopS : Nat.Coprime a' S := coprime_self_add hcop
    let j0 := S / 2
    have hj0_lt : j0 < S := by dsimp [j0]; omega
    rcases exists_mem_Ico_mul_mod_eq (a := a') (M := S) (x₀ := 0) (r := j0)
      (by omega) hcopS hj0_lt with ⟨k, _, _, hk⟩
    refine ⟨(k : ℝ) / ((g * S : ℕ) : ℝ), ?_, ?_⟩
    · have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg)
      have hSR : (S : ℝ) ≠ 0 := by exact_mod_cast (show S ≠ 0 by omega)
      have heq : (k : ℝ) / ((g * S : ℕ) : ℝ) * (a : ℝ) = ((k * a' : ℕ) : ℝ) / (S : ℝ) := by
        rw [ha_eq]; push_cast; field_simp [hgR, hSR]
      rw [heq]
      have hmod : (k * a') % S = j0 := by rw [Nat.mul_comm]; exact hk
      have hmZ : (((k * a' : ℕ) : ℤ) % (S : ℤ)) = ((j0 : ℕ) : ℤ) := by
        have : (k * a') % S = j0 := hmod
        omega
      have h3 := div_le_distInt_div_of_emod (a := ((k * a' : ℕ) : ℤ)) (q := (S : ℤ))
        (c := 1) (d := 3) (by exact_mod_cast (show 0 < S by omega)) (by omega)
        (by rw [hmZ]; dsimp [j0]; omega)
        (by rw [hmZ]; dsimp [j0]; omega)
      simpa using h3
    · have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg)
      have hSR : (S : ℝ) ≠ 0 := by exact_mod_cast (show S ≠ 0 by omega)
      have heq : (k : ℝ) / ((g * S : ℕ) : ℝ) * (b : ℝ) =
          (k : ℝ) - ((k * a' : ℕ) : ℝ) / (S : ℝ) := by
        have hb'_eq : (b' : ℝ) = (S : ℝ) - (a' : ℝ) := by
          have hR : (a' : ℝ) + (b' : ℝ) = (S : ℝ) := by exact_mod_cast (rfl : a' + b' = S)
          linarith
        rw [hb_eq]; push_cast; rw [hb'_eq]; field_simp [hgR, hSR]
      have hdist : distInt ((k : ℝ) - ((k * a' : ℕ) : ℝ) / (S : ℝ)) =
          distInt (((k * a' : ℕ) : ℝ) / (S : ℝ)) := by
        have h1 : (k : ℝ) - ((k * a' : ℕ) : ℝ) / (S : ℝ) =
            -(((k * a' : ℕ) : ℝ) / (S : ℝ)) + ((k : ℤ) : ℝ) := by push_cast; ring
        rw [h1, distInt_add_int, distInt_neg]
      rw [heq, hdist]
      have hmod : (k * a') % S = j0 := by rw [Nat.mul_comm]; exact hk
      have hmZ : (((k * a' : ℕ) : ℤ) % (S : ℤ)) = ((j0 : ℕ) : ℤ) := by omega
      have h3 := div_le_distInt_div_of_emod (a := ((k * a' : ℕ) : ℤ)) (q := (S : ℤ))
        (c := 1) (d := 3) (by exact_mod_cast (show 0 < S by omega)) (by omega)
        (by rw [hmZ]; dsimp [j0]; omega)
        (by rw [hmZ]; dsimp [j0]; omega)
      simpa using h3

/-- Helper case of `LRC(3)`: two distinct odd positive naturals `u < v` and one multiple of `4`
(`w % 4 = 0`, `w > 0`) with `gcd(gcd(u, v), w) = 1`. -/
private lemma lonely_runner_two_odd_one_mul_four {u v w : ℕ}
    (hu : 0 < u) (huv : u < v) (hw : 0 < w)
    (hu_odd : u % 2 = 1) (hv_odd : v % 2 = 1) (hw4 : w % 4 = 0)
    (hcop3 : Nat.Coprime (Nat.gcd u v) w) :
    ∃ t : ℝ, (1 / 4 : ℝ) ≤ distInt (t * (u : ℝ)) ∧
      (1 / 4 : ℝ) ≤ distInt (t * (v : ℝ)) ∧
      (1 / 4 : ℝ) ≤ distInt (t * (w : ℝ)) := by
  by_cases hwv : v ≤ w
  · refine ⟨(1 : ℝ) / 2 + 1 / (4 * (w : ℝ)), ?_, ?_, ?_⟩
    · have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
      have heq : ((1 : ℝ) / 2 + 1 / (4 * (w : ℝ))) * (u : ℝ) =
          ((u : ℤ) : ℝ) / 2 + (u : ℝ) / (4 * (w : ℝ)) := by push_cast; ring
      have hlip := abs_distInt_sub_distInt_le
        (((u : ℤ) : ℝ) / 2 + (u : ℝ) / (4 * (w : ℝ))) (((u : ℤ) : ℝ) / 2)
      have hhalf : distInt (((u : ℤ) : ℝ) / 2) = 1 / 2 :=
        distInt_odd_div_two (by exact_mod_cast hu_odd)
      have hdiff : |(((u : ℤ) : ℝ) / 2 + (u : ℝ) / (4 * (w : ℝ))) - ((u : ℤ) : ℝ) / 2| ≤ 1 / 4 := by
        have hsimp : (((u : ℤ) : ℝ) / 2 + (u : ℝ) / (4 * (w : ℝ))) - ((u : ℤ) : ℝ) / 2 =
            (u : ℝ) / (4 * (w : ℝ)) := by ring
        rw [hsimp, abs_of_nonneg (div_nonneg (by positivity) (by positivity))]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have huw : (u : ℝ) ≤ (w : ℝ) := by exact_mod_cast (le_of_lt (lt_of_lt_of_le huv hwv))
        linarith
      rw [heq]
      rw [hhalf] at hlip
      have h1 := (abs_le.mp (le_trans hlip hdiff)).1
      linarith
    · have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
      have heq : ((1 : ℝ) / 2 + 1 / (4 * (w : ℝ))) * (v : ℝ) =
          ((v : ℤ) : ℝ) / 2 + (v : ℝ) / (4 * (w : ℝ)) := by push_cast; ring
      have hlip := abs_distInt_sub_distInt_le
        (((v : ℤ) : ℝ) / 2 + (v : ℝ) / (4 * (w : ℝ))) (((v : ℤ) : ℝ) / 2)
      have hhalf : distInt (((v : ℤ) : ℝ) / 2) = 1 / 2 :=
        distInt_odd_div_two (by exact_mod_cast hv_odd)
      have hdiff : |(((v : ℤ) : ℝ) / 2 + (v : ℝ) / (4 * (w : ℝ))) - ((v : ℤ) : ℝ) / 2| ≤ 1 / 4 := by
        have hsimp : (((v : ℤ) : ℝ) / 2 + (v : ℝ) / (4 * (w : ℝ))) - ((v : ℤ) : ℝ) / 2 =
            (v : ℝ) / (4 * (w : ℝ)) := by ring
        rw [hsimp, abs_of_nonneg (div_nonneg (by positivity) (by positivity))]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hvw : (v : ℝ) ≤ (w : ℝ) := by exact_mod_cast hwv
        linarith
      rw [heq]
      rw [hhalf] at hlip
      have h1 := (abs_le.mp (le_trans hlip hdiff)).1
      linarith
    · have hm_pos : 0 < w / 2 := by omega
      let m := w / 2
      have hw_eqm : w = 2 * m := by dsimp [m]; omega
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm_pos)
      have heq : ((1 : ℝ) / 2 + 1 / (4 * (w : ℝ))) * (w : ℝ) =
          (1 : ℝ) / 4 + ((m : ℤ) : ℝ) := by
        rw [hw_eqm]; push_cast; field_simp [hmR]; ring
      rw [heq, distInt_add_int]
      have h4 := quarter_le_distInt_nat_div (a := 1) (q := 4) (by omega) (by omega) (by omega)
      simpa using h4
  · have hlt_wv : w < v := not_le.mp hwv
    let g := Nat.gcd u v
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v hu
    have hg_odd : g % 2 = 1 := by
      rcases Nat.gcd_dvd_left u v with ⟨k, hk⟩
      have hgk : (g * k) % 2 = 1 := by rw [← hk]; exact hu_odd
      rcases Nat.mod_two_eq_zero_or_one g with hg0 | hg1
      · rw [Nat.mul_mod, hg0] at hgk; simp at hgk
      · exact hg1
    by_cases hg3 : 3 ≤ g
    · let w2 := w / 2
      have hw_eq2 : w = 2 * w2 := by dsimp [w2]; omega
      let r_tar := ((g - 1) / 2 + g - (w2 % g)) % g
      rcases exists_mem_Ico_mul_mod_eq (a := w) (M := g) (x₀ := 0) (r := r_tar)
        hg_pos hcop3.symm (Nat.mod_lt _ hg_pos) with ⟨q, _, _, hq⟩
      refine ⟨((2 * q + 1 : ℕ) : ℝ) / ((2 * g : ℕ) : ℝ), ?_, ?_, ?_⟩
      · have hdvd_gu : g ∣ u := Nat.gcd_dvd_left u v
        rcases hdvd_gu with ⟨u0, hu0⟩
        have hu0_odd : u0 % 2 = 1 := by
          have hgu : (g * u0) % 2 = 1 := by rw [← hu0]; exact hu_odd
          rcases Nat.mod_two_eq_zero_or_one u0 with h0 | h1
          · rw [Nat.mul_mod, h0] at hgu; simp at hgu
          · exact h1
        have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg_pos)
        have heq : ((2 * q + 1 : ℕ) : ℝ) / ((2 * g : ℕ) : ℝ) * (u : ℝ) =
            (((2 * q + 1) * u0 : ℕ) : ℤ) / (2 : ℝ) := by
          rw [hu0]; push_cast; field_simp [hgR]
        rw [heq, distInt_odd_div_two]
        · norm_num
        · have hodd_prod : ((2 * q + 1) * u0) % 2 = 1 := by
            rw [Nat.mul_mod]; simp [hu0_odd]
          exact_mod_cast hodd_prod
      · have hdvd_gv : g ∣ v := Nat.gcd_dvd_right u v
        rcases hdvd_gv with ⟨v0, hv0⟩
        have hv0_odd : v0 % 2 = 1 := by
          have hgv : (g * v0) % 2 = 1 := by rw [← hv0]; exact hv_odd
          rcases Nat.mod_two_eq_zero_or_one v0 with h0 | h1
          · rw [Nat.mul_mod, h0] at hgv; simp at hgv
          · exact h1
        have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg_pos)
        have heq : ((2 * q + 1 : ℕ) : ℝ) / ((2 * g : ℕ) : ℝ) * (v : ℝ) =
            (((2 * q + 1) * v0 : ℕ) : ℤ) / (2 : ℝ) := by
          rw [hv0]; push_cast; field_simp [hgR]
        rw [heq, distInt_odd_div_two]
        · norm_num
        · have hodd_prod : ((2 * q + 1) * v0) % 2 = 1 := by
            rw [Nat.mul_mod]; simp [hv0_odd]
          exact_mod_cast hodd_prod
      · have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg_pos)
        have heq : ((2 * q + 1 : ℕ) : ℝ) / ((2 * g : ℕ) : ℝ) * (w : ℝ) =
            (((2 * q + 1) * w2 : ℕ) : ℝ) / (g : ℝ) := by
          have hw2R : (w : ℝ) = 2 * (w2 : ℝ) := by exact_mod_cast hw_eq2
          rw [hw2R]; push_cast; field_simp [hgR]
        rw [heq]
        have hmod_eq : (((2 * q + 1) * w2) % g) = (g - 1) / 2 := by
          have h1 : (2 * q + 1) * w2 = w * q + w2 := by rw [hw_eq2]; ring
          rw [h1, Nat.add_mod, hq]
          dsimp [r_tar]
          rw [← Nat.add_mod]
          have hlt1 : (g - 1) / 2 < g := by omega
          have hlt2 : w2 % g < g := Nat.mod_lt w2 hg_pos
          have hw2_decomp : g * (w2 / g) + w2 % g = w2 := Nat.div_add_mod w2 g
          have hsum : (g - 1) / 2 + g - w2 % g + w2 = (g - 1) / 2 + g * (w2 / g + 1) := by
            have : g * (w2 / g + 1) = g * (w2 / g) + g := by ring
            omega
          rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1]
        apply quarter_le_distInt_nat_div hg_pos <;> rw [hmod_eq] <;> omega
    · have hg1 : g = 1 := by omega
      have hcop_uv : Nat.Coprime u v := hg1
      let S := u + v
      have hS_even : S % 2 = 0 := by dsimp [S]; omega
      have hS_ge4 : 4 ≤ S := by dsimp [S]; omega
      have hcop_uS : Nat.Coprime u S := coprime_self_add hcop_uv
      let d := Nat.gcd w S
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left S hw
      have hd_even : 2 ∣ d := Nat.dvd_gcd (by omega) (by omega)
      let S' := S / d
      let w' := w / d
      have hS_eq : S = d * S' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right w S)).symm
      have hw_eq : w = d * w' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left w S)).symm
      have hS'_ge2 : 2 ≤ S' := by
        have hlt_wS : w < S := by dsimp [S]; omega
        by_contra hlt2
        have hle1 : S' ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
        · rw [h0, Nat.mul_zero] at hS_eq; omega
        · rw [h1, Nat.mul_one] at hS_eq
          have hd_le_w : d ≤ w := Nat.le_of_dvd hw (Nat.gcd_dvd_left w S)
          omega
      have hcop_w'S' : Nat.Coprime w' S' := Nat.coprime_div_gcd_div_gcd hd_pos
      rcases exists_mem_Ico_mul_mod_eq (a := u) (M := S) (x₀ := 0) (r := 1)
        (by omega) hcop_uS (by omega) with ⟨u_inv, _, _, hu_inv⟩
      have hcop_uinv_S : Nat.Coprime u_inv S :=
        coprime_of_mul_mod_eq_one (u := u) hu_inv
      have hcop_uinv_S' : Nat.Coprime u_inv S' :=
        hcop_uinv_S.coprime_dvd_right ⟨d, by rw [hS_eq, Nat.mul_comm]⟩
      have hcop_prod : Nat.Coprime (w' * u_inv) S' := hcop_w'S'.mul_left hcop_uinv_S'
      let x0 := (S + 3) / 4
      have hx0_lo : S ≤ 4 * x0 := by dsimp [x0]; omega
      have hx0_hi : 4 * (x0 + S' - 1) ≤ 3 * S := by
        rcases hd_even with ⟨m_d, hm_d⟩
        have hm_d_pos : 1 ≤ m_d := by
          by_contra h0
          have : m_d = 0 := by omega
          rw [this] at hm_d; omega
        have h2S' : 2 * S' ≤ S := by
          calc 2 * S' ≤ (2 * m_d) * S' := Nat.mul_le_mul_right S' (by omega)
          _ = S := by rw [← hm_d, ← hS_eq]
        dsimp [x0]; omega
      let r_tar := S' / 2
      rcases exists_mem_Ico_mul_mod_eq (a := w' * u_inv) (M := S') (x₀ := x0) (r := r_tar)
        (by omega) hcop_prod (by dsimp [r_tar]; omega) with ⟨j, hj_lo, hj_hi, hj_mod⟩
      let k := (u_inv * j) % S
      refine ⟨(k : ℝ) / (S : ℝ), ?_, ?_, ?_⟩
      · have hSR : (S : ℝ) ≠ 0 := by exact_mod_cast (show S ≠ 0 by omega)
        have heq : (k : ℝ) / (S : ℝ) * (u : ℝ) = ((k * u : ℕ) : ℝ) / (S : ℝ) := by
          push_cast; ring
        rw [heq]
        have hku_mod : (k * u) % S = j := by
          dsimp [k]
          rw [Nat.mod_mul_mod]
          have h1 : u_inv * j * u = (u * u_inv) * j := by ring
          rw [h1, ← Nat.mod_mul_mod, hu_inv, Nat.one_mul]
          exact Nat.mod_eq_of_lt (by omega)
        apply quarter_le_distInt_nat_div (by omega) <;> rw [hku_mod] <;> omega
      · have hSR : (S : ℝ) ≠ 0 := by exact_mod_cast (show S ≠ 0 by omega)
        have hv_eq : (v : ℝ) = (S : ℝ) - (u : ℝ) := by
          have hR : (u : ℝ) + (v : ℝ) = (S : ℝ) := by exact_mod_cast (rfl : u + v = S)
          linarith
        have heq : (k : ℝ) / (S : ℝ) * (v : ℝ) = (k : ℝ) - ((k * u : ℕ) : ℝ) / (S : ℝ) := by
          rw [hv_eq]; push_cast; field_simp [hSR]
        have hdist : distInt ((k : ℝ) - ((k * u : ℕ) : ℝ) / (S : ℝ)) =
            distInt (((k * u : ℕ) : ℝ) / (S : ℝ)) := by
          have h1 : (k : ℝ) - ((k * u : ℕ) : ℝ) / (S : ℝ) =
              -(((k * u : ℕ) : ℝ) / (S : ℝ)) + ((k : ℤ) : ℝ) := by push_cast; ring
          rw [h1, distInt_add_int, distInt_neg]
        rw [heq, hdist]
        have hku_mod : (k * u) % S = j := by
          dsimp [k]
          rw [Nat.mod_mul_mod]
          have h1 : u_inv * j * u = (u * u_inv) * j := by ring
          rw [h1, ← Nat.mod_mul_mod, hu_inv, Nat.one_mul]
          exact Nat.mod_eq_of_lt (by omega)
        apply quarter_le_distInt_nat_div (by omega) <;> rw [hku_mod] <;> omega
      · have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hd_pos)
        have hS'R : (S' : ℝ) ≠ 0 := by exact_mod_cast (show S' ≠ 0 by omega)
        have heq : (k : ℝ) / (S : ℝ) * (w : ℝ) = ((k * w' : ℕ) : ℝ) / (S' : ℝ) := by
          rw [hS_eq, hw_eq]; push_cast; field_simp [hdR, hS'R]
        rw [heq]
        have hkw_mod : (k * w') % S' = r_tar := by
          have hdvdS : S' ∣ S := ⟨d, by rw [hS_eq, Nat.mul_comm]⟩
          dsimp [k]
          have h1 : ((u_inv * j) % S * w') % S' = ((u_inv * j) * w') % S' := by
            rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ hdvdS, ← Nat.mul_mod]
          rw [h1]
          have h2 : u_inv * j * w' = w' * u_inv * j := by ring
          rw [h2, hj_mod]
        apply quarter_le_distInt_nat_div (by omega) <;> rw [hkw_mod] <;> dsimp [r_tar] <;> omega

/-- Three-runner theorem (`LRC(3)`) for three positive naturals `a, b, c > 0`. -/
lemma lonely_runner_three_nat {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ t : ℝ, (1 / 4 : ℝ) ≤ distInt (t * (a : ℝ)) ∧
      (1 / 4 : ℝ) ≤ distInt (t * (b : ℝ)) ∧
      (1 / 4 : ℝ) ≤ distInt (t * (c : ℝ)) := by
  by_cases hab : a = b
  · rcases lonely_runner_two_nat ha hc with ⟨t, h1, h2⟩
    exact ⟨t, by linarith, by rw [← hab]; linarith, by linarith⟩
  by_cases hac : a = c
  · rcases lonely_runner_two_nat ha hb with ⟨t, h1, h2⟩
    exact ⟨t, by linarith, by linarith, by rw [← hac]; linarith⟩
  by_cases hbc : b = c
  · rcases lonely_runner_two_nat ha hb with ⟨t, h1, h2⟩
    exact ⟨t, by linarith, by linarith, by rw [← hbc]; linarith⟩
  let g := Nat.gcd (Nat.gcd a b) c
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hc
  let a' := a / g
  let b' := b / g
  let c' := c / g
  have hdvd_a : g ∣ a := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left a b)
  have hdvd_b : g ∣ b := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right a b)
  have hdvd_c : g ∣ c := Nat.gcd_dvd_right _ _
  have ha_eq : a = g * a' := (Nat.mul_div_cancel' hdvd_a).symm
  have hb_eq : b = g * b' := (Nat.mul_div_cancel' hdvd_b).symm
  have hc_eq : c = g * c' := (Nat.mul_div_cancel' hdvd_c).symm
  have ha' : 0 < a' := Nat.div_pos (Nat.le_of_dvd ha hdvd_a) hg
  have hb' : 0 < b' := Nat.div_pos (Nat.le_of_dvd hb hdvd_b) hg
  have hc' : 0 < c' := Nat.div_pos (Nat.le_of_dvd hc hdvd_c) hg
  have hab' : a' ≠ b' := fun h ↦ hab (by rw [ha_eq, hb_eq, h])
  have hac' : a' ≠ c' := fun h ↦ hac (by rw [ha_eq, hc_eq, h])
  have hbc' : b' ≠ c' := fun h ↦ hbc (by rw [hb_eq, hc_eq, h])
  have hgcd3 : Nat.gcd (Nat.gcd a' b') c' = 1 := by
    have hmul : g * Nat.gcd (Nat.gcd a' b') c' = g := by
      have h1 : g * Nat.gcd (Nat.gcd a' b') c' = Nat.gcd (g * Nat.gcd a' b') (g * c') :=
        (Nat.gcd_mul_left g _ _).symm
      have h2 : g * Nat.gcd a' b' = Nat.gcd (g * a') (g * b') :=
        (Nat.gcd_mul_left g a' b').symm
      rw [h1, h2, ← ha_eq, ← hb_eq, ← hc_eq]
    have h1 : g * Nat.gcd (Nat.gcd a' b') c' = g * 1 := by simpa using hmul
    exact Nat.eq_of_mul_eq_mul_left hg h1
  suffices hprim : ∃ t : ℝ, (1 / 4 : ℝ) ≤ distInt (t * (a' : ℝ)) ∧
      (1 / 4 : ℝ) ≤ distInt (t * (b' : ℝ)) ∧
      (1 / 4 : ℝ) ≤ distInt (t * (c' : ℝ)) by
    rcases hprim with ⟨t, h1, h2, h3⟩
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg)
    refine ⟨t / (g : ℝ), ?_, ?_, ?_⟩
    · have : t / (g : ℝ) * (a : ℝ) = t * (a' : ℝ) := by rw [ha_eq]; push_cast; field_simp [hgR]
      rwa [this]
    · have : t / (g : ℝ) * (b : ℝ) = t * (b' : ℝ) := by rw [hb_eq]; push_cast; field_simp [hgR]
      rwa [this]
    · have : t / (g : ℝ) * (c : ℝ) = t * (c' : ℝ) := by rw [hc_eq]; push_cast; field_simp [hgR]
      rwa [this]
  have h_one_odd_two_even : ∀ (u v w : ℕ), 0 < u → 0 < v → 0 < w →
      u % 2 = 1 → v % 2 = 0 → w % 2 = 0 →
      ∃ t : ℝ, (1 / 4 : ℝ) ≤ distInt (t * (u : ℝ)) ∧
        (1 / 4 : ℝ) ≤ distInt (t * (v : ℝ)) ∧
        (1 / 4 : ℝ) ≤ distInt (t * (w : ℝ)) := by
    intro u v w hu hv hw huo hve hwe
    let v2 := v / 2
    let w2 := w / 2
    have hv_eq : v = 2 * v2 := by dsimp [v2]; omega
    have hw_eq : w = 2 * w2 := by dsimp [w2]; omega
    rcases lonely_runner_two_nat (a := v2) (b := w2) (by dsimp [v2]; omega) (by dsimp [w2]; omega)
      with ⟨s, hsv, hsw⟩
    by_cases hsu : (1 / 4 : ℝ) ≤ distInt ((s / 2) * (u : ℝ))
    · refine ⟨s / 2, hsu, ?_, ?_⟩
      · have : (s / 2) * (v : ℝ) = s * (v2 : ℝ) := by rw [hv_eq]; push_cast; ring
        rw [this]; linarith
      · have : (s / 2) * (w : ℝ) = s * (w2 : ℝ) := by rw [hw_eq]; push_cast; ring
        rw [this]; linarith
    · refine ⟨s / 2 + 1 / 2, ?_, ?_, ?_⟩
      · let u2 := u / 2
        have hu_eq : u = 2 * u2 + 1 := by dsimp [u2]; omega
        have hu_half : (s / 2 + 1 / 2) * (u : ℝ) =
            (s / 2) * (u : ℝ) + 1 / 2 + ((u2 : ℤ) : ℝ) := by
          have huR : (u : ℝ) = 2 * (u2 : ℝ) + 1 := by exact_mod_cast hu_eq
          push_cast
          linarith
        rw [hu_half, distInt_add_int, distInt_add_half]
        linarith
      · have : (s / 2 + 1 / 2) * (v : ℝ) = s * (v2 : ℝ) + ((v2 : ℤ) : ℝ) := by
          rw [hv_eq]; push_cast; ring
        rw [this, distInt_add_int]; linarith
      · have : (s / 2 + 1 / 2) * (w : ℝ) = s * (w2 : ℝ) + ((w2 : ℤ) : ℝ) := by
          rw [hw_eq]; push_cast; ring
        rw [this, distInt_add_int]; linarith
  have h_two_odd_one_even : ∀ (u v w : ℕ), 0 < u → 0 < v → 0 < w → u ≠ v →
      u % 2 = 1 → v % 2 = 1 → w % 2 = 0 → Nat.gcd (Nat.gcd u v) w = 1 →
      ∃ t : ℝ, (1 / 4 : ℝ) ≤ distInt (t * (u : ℝ)) ∧
        (1 / 4 : ℝ) ≤ distInt (t * (v : ℝ)) ∧
        (1 / 4 : ℝ) ≤ distInt (t * (w : ℝ)) := by
    intro u v w hu hv hw huv_ne huo hvo hwe hcop_uvw
    by_cases hw4 : w % 4 = 0
    · rcases lt_or_gt_of_ne huv_ne with hlt | hgt
      · exact lonely_runner_two_odd_one_mul_four hu hlt hw huo hvo hw4 hcop_uvw
      · have hcop_vu : Nat.gcd (Nat.gcd v u) w = 1 := by rw [Nat.gcd_comm v u]; exact hcop_uvw
        rcases lonely_runner_two_odd_one_mul_four hv hgt hw hvo huo hw4 hcop_vu with
          ⟨t, h1, h2, h3⟩
        exact ⟨t, h2, h1, h3⟩
    · refine ⟨1 / 4, ?_, ?_, ?_⟩
      · have : (1 / 4 : ℝ) * (u : ℝ) = (u : ℝ) / ((4 : ℕ) : ℝ) := by norm_num; ring
        rw [this]; apply quarter_le_distInt_nat_div (by omega) <;> omega
      · have : (1 / 4 : ℝ) * (v : ℝ) = (v : ℝ) / ((4 : ℕ) : ℝ) := by norm_num; ring
        rw [this]; apply quarter_le_distInt_nat_div (by omega) <;> omega
      · have : (1 / 4 : ℝ) * (w : ℝ) = (w : ℝ) / ((4 : ℕ) : ℝ) := by norm_num; ring
        rw [this]; apply quarter_le_distInt_nat_div (by omega) <;> omega
  rcases Nat.mod_two_eq_zero_or_one a' with ha2 | ha2 <;>
  rcases Nat.mod_two_eq_zero_or_one b' with hb2 | hb2 <;>
  rcases Nat.mod_two_eq_zero_or_one c' with hc2 | hc2
  · exfalso
    have h2 : 2 ∣ Nat.gcd (Nat.gcd a' b') c' :=
      Nat.dvd_gcd (Nat.dvd_gcd (by omega) (by omega)) (by omega)
    rw [hgcd3] at h2; omega
  · rcases h_one_odd_two_even c' a' b' hc' ha' hb' hc2 ha2 hb2 with ⟨t, h1, h2, h3⟩
    exact ⟨t, h2, h3, h1⟩
  · rcases h_one_odd_two_even b' a' c' hb' ha' hc' hb2 ha2 hc2 with ⟨t, h1, h2, h3⟩
    exact ⟨t, h2, h1, h3⟩
  · have hcop_bca : Nat.gcd (Nat.gcd b' c') a' = 1 := by
      calc Nat.gcd (Nat.gcd b' c') a' = Nat.gcd a' (Nat.gcd b' c') := Nat.gcd_comm _ _
      _ = Nat.gcd (Nat.gcd a' b') c' := (Nat.gcd_assoc a' b' c').symm
      _ = 1 := hgcd3
    rcases h_two_odd_one_even b' c' a' hb' hc' ha' hbc' hb2 hc2 ha2 hcop_bca with ⟨t, h1, h2, h3⟩
    exact ⟨t, h3, h1, h2⟩
  · rcases h_one_odd_two_even a' b' c' ha' hb' hc' ha2 hb2 hc2 with ⟨t, h1, h2, h3⟩
    exact ⟨t, h1, h2, h3⟩
  · have hcop_acb : Nat.gcd (Nat.gcd a' c') b' = 1 := by
      rw [Nat.gcd_assoc, Nat.gcd_comm c' b', ← Nat.gcd_assoc]; exact hgcd3
    rcases h_two_odd_one_even a' c' b' ha' hc' hb' hac' ha2 hc2 hb2 hcop_acb with ⟨t, h1, h2, h3⟩
    exact ⟨t, h1, h3, h2⟩
  · rcases h_two_odd_one_even a' b' c' ha' hb' hc' hab' ha2 hb2 hc2 hgcd3 with ⟨t, h1, h2, h3⟩
    exact ⟨t, h1, h2, h3⟩
  · refine ⟨1 / 2, ?_, ?_, ?_⟩
    · have : (1 / 2 : ℝ) * (a' : ℝ) = ((a' : ℤ) : ℝ) / 2 := by push_cast; ring
      rw [this, distInt_odd_div_two (by exact_mod_cast ha2)]; norm_num
    · have : (1 / 2 : ℝ) * (b' : ℝ) = ((b' : ℤ) : ℝ) / 2 := by push_cast; ring
      rw [this, distInt_odd_div_two (by exact_mod_cast hb2)]; norm_num
    · have : (1 / 2 : ℝ) * (c' : ℝ) = ((c' : ℤ) : ℝ) / 2 := by push_cast; ring
      rw [this, distInt_odd_div_two (by exact_mod_cast hc2)]; norm_num

/-- **Three-Speed Lonely Runner Theorem with Repeated/Signed Speeds (`LRC(≤ 3)`)**:
for every `m : ℕ` and every tuple `v : Fin m → ℤ` of nonzero integers whose absolute values
take at most `3` distinct values, there exists `t : ℝ` such that `1 / 4 ≤ distInt (t * v i)`
for all `i : Fin m`. -/
theorem lonely_runner_le_three_distinct_abs {m : ℕ} (v : Fin m → ℤ)
    (hnz : ∀ i : Fin m, v i ≠ 0)
    (hcard : (Finset.univ.image fun i : Fin m ↦ (v i).natAbs).card ≤ 3) :
    ∃ t : ℝ, ∀ i : Fin m, (1 / 4 : ℝ) ≤ distInt (t * (v i : ℝ)) := by
  let S := Finset.univ.image fun i : Fin m ↦ (v i).natAbs
  have hS_le3 : S.card ≤ 3 := hcard
  have hS_pos : ∀ x ∈ S, 0 < x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Int.natAbs_pos.mpr (hnz i)
  have hS_lrc : ∃ t : ℝ, ∀ x ∈ S, (1 / 4 : ℝ) ≤ distInt (t * (x : ℝ)) := by
    by_cases h0 : S.card = 0
    · refine ⟨0, fun x hx ↦ ?_⟩
      rw [Finset.card_eq_zero.mp h0] at hx
      exact (Finset.notMem_empty x hx).elim
    by_cases h1 : S.card = 1
    · rcases Finset.card_eq_one.mp h1 with ⟨a, haS⟩
      have ha : 0 < a := hS_pos a (by rw [haS]; exact Finset.mem_singleton_self a)
      rcases lonely_runner_three_nat ha ha ha with ⟨t, ht, _, _⟩
      refine ⟨t, fun x hx ↦ ?_⟩
      rw [haS, Finset.mem_singleton] at hx
      rwa [hx]
    by_cases h2 : S.card = 2
    · rcases Finset.card_eq_two.mp h2 with ⟨a, b, _, habS⟩
      have ha : 0 < a := hS_pos a (by rw [habS]; exact Finset.mem_insert_self a {b})
      have hb : 0 < b := hS_pos b (by
        rw [habS]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      rcases lonely_runner_three_nat ha hb hb with ⟨t, hta, htb, _⟩
      refine ⟨t, fun x hx ↦ ?_⟩
      rw [habS] at hx
      rcases Finset.mem_insert.mp hx with rfl | hxb
      · exact hta
      · rw [Finset.mem_singleton.mp hxb]; exact htb
    · have h3 : S.card = 3 := by omega
      rcases Finset.card_eq_three.mp h3 with ⟨a, b, c, _, _, _, habcS⟩
      have ha : 0 < a := hS_pos a (by rw [habcS]; simp)
      have hb : 0 < b := hS_pos b (by rw [habcS]; simp)
      have hc : 0 < c := hS_pos c (by rw [habcS]; simp)
      rcases lonely_runner_three_nat ha hb hc with ⟨t, hta, htb, htc⟩
      refine ⟨t, fun x hx ↦ ?_⟩
      rw [habcS] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hta
      · exact htb
      · exact htc
  rcases hS_lrc with ⟨t, ht⟩
  refine ⟨t, fun i ↦ ?_⟩
  have hmem : (v i).natAbs ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hti := ht (v i).natAbs hmem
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

end TruthMines.LonelyRunnerCodimensionThree
