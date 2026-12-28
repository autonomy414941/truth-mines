module

public import TruthMines.Results.ZarembaHyperbinaryRadical.ContinuedFractionBridge


set_option autoImplicit false

/-!
# Sound Euclidean Kernel Checker for `¬ ZarembaBounded q M` and Sharpness Theorems

This module provides a pure-`ℕ` fuel-bounded Euclidean partial-quotient checker
(`checkNotZarembaBounded q M`) over a balanced binary range tree of depth `8`, proved sound against
Mathlib's `GenContFract.of ((a : ℚ) / (q : ℚ))` without `native_decide`, certifying:

* failure of Hensley's bound `4` at `q = 6` (`¬ ZarembaBounded 6 4`), `q = 54`
  (`¬ ZarembaBounded 54 4`), and `q = 150` (`¬ ZarembaBounded 150 4`), certifying the entire
  classical exceptional set `{6, 54, 150}` (OEIS A195901) inside the three-parameter `5`-smooth
  cone `2^a · 3^b · 5^c` (`b + c ≤ 2 a + 4`, `b &&& c = 0`);
* strict optimality of the uniform bound `M = 4` for `{6^n : n ≥ 2}` via `6^3 = 216`
  (`¬ ZarembaBounded (6 ^ 3) 3`);
* strict optimality of the uniform bound `M = 4` for `{20^n : n ≥ 1}` and `{2 · 10^n : n ≥ 0}`
  via `20^1 = 2 · 10^1 = 20` (`¬ ZarembaBounded 20 3`).
-/

@[expose] public section

namespace TruthMines.Results.ZarembaFourPowers

open TruthMines.Results.ZarembaHyperbinaryRadical

/-- Pure `ℕ` fuel-bounded Euclidean check returning `true` when either `gcd(x, y) > 1` (detected at
termination `y = 0` with `1 < x`) or some Euclidean quotient satisfies `M < x / y`. -/
def euclidBadOrNotCoprime : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, x, y, M =>
    if y == 0 then decide (1 < x)
    else if decide (M < x / y) then true
    else euclidBadOrNotCoprime fuel y (x % y) M

/-- Balanced binary conjunction over `[lo, hi)` of depth `d` (preventing unary list stack depth in
kernel `rfl` reductions). -/
def allBinary : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, hi, f =>
    if decide (lo < hi) then f lo && (lo + 1 == hi) else true
  | d + 1, lo, hi, f =>
    if decide (hi ≤ lo) then true
    else
      let mid := (lo + hi) / 2
      allBinary d lo mid f && allBinary d mid hi f

private theorem allBinary_sound :
    ∀ (d lo hi a : ℕ) (f : ℕ → Bool),
      allBinary d lo hi f = true → lo ≤ a → a < hi → f a = true
  | 0, lo, hi, a, f, h, hlo, hhi => by
    unfold allBinary at h
    have hlt : lo < hi := lt_of_le_of_lt hlo hhi
    simp only [decide_eq_true hlt, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
    have ha : a = lo := by omega
    subst ha
    exact h.1
  | d + 1, lo, hi, a, f, h, hlo, hhi => by
    unfold allBinary at h
    have hnle : ¬ (hi ≤ lo) := by omega
    simp only [decide_eq_false hnle, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases ham : a < (lo + hi) / 2
    · exact allBinary_sound d lo ((lo + hi) / 2) a f h.1 hlo ham
    · exact allBinary_sound d ((lo + hi) / 2) hi a f h.2 (by omega) hhi

/-- Pure `ℕ` finite scan returning `true` when every coprime numerator `1 ≤ a < q` (`q ≤ 257`)
has a partial quotient strictly exceeding `M` within `16` Euclidean steps. -/
def checkNotZarembaBounded (q M : ℕ) : Bool :=
  decide (2 ≤ q) &&
  allBinary 8 1 q (fun a => euclidBadOrNotCoprime 16 q a M)

private theorem partDens_get_eq_stream_map (x : ℚ) (n : ℕ) :
    (GenContFract.of x).partDens.get? n =
      (GenContFract.IntFractPair.stream x (n + 1)).map (fun p => (p.b : ℚ)) := by
  simp only [GenContFract.of, GenContFract.partDens, GenContFract.IntFractPair.seq1,
    Stream'.Seq.map, Stream'.Seq.get?, Stream'.Seq.tail, Stream'.map, Stream'.get, Stream'.tail,
    Option.map_map]
  rfl

private theorem div_eq_mod_div_add_floor {q a : ℕ} (ha : 1 ≤ a) :
    (q : ℚ) / (a : ℚ) = ((q % a : ℕ) : ℚ) / (a : ℚ) + ((((q / a : ℕ) : ℤ)) : ℚ) := by
  set d : ℕ := q / a
  set r : ℕ := q % a
  have hdiv : a * d + r = q := Nat.div_add_mod q a
  have hq_cast : (q : ℚ) = (a : ℚ) * (d : ℚ) + (r : ℚ) := by
    exact_mod_cast hdiv.symm
  have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  rw [hq_cast, add_div, mul_div_cancel_left₀ _ ha_ne, add_comm]
  simp

private theorem partDens_zero_rat_div {q a : ℕ} (ha : 1 ≤ a) (haq : a < q) :
    (GenContFract.of ((a : ℚ) / (q : ℚ))).partDens.get? 0 = some ((q / a : ℕ) : ℚ) := by
  set v : ℚ := (a : ℚ) / (q : ℚ)
  set d : ℕ := q / a
  set r : ℕ := q % a
  have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have hlt : (a : ℚ) < (q : ℚ) := by exact_mod_cast haq
  have hq_pos : (0 : ℚ) < (q : ℚ) := lt_trans ha_pos hlt
  have hv0 : 0 < v := div_pos ha_pos hq_pos
  have hv1 : v < 1 := (div_lt_one hq_pos).mpr hlt
  have hfr_v : Int.fract v = v := Int.fract_eq_self.mpr ⟨le_of_lt hv0, hv1⟩
  have hfr_ne : Int.fract v ≠ 0 := by rw [hfr_v]; exact ne_of_gt hv0
  have hmod_lt : (r : ℚ) < (a : ℚ) := by exact_mod_cast Nat.mod_lt q (by omega)
  have hu0 : (0 : ℚ) ≤ (r : ℚ) / (a : ℚ) := by positivity
  have hu1 : (r : ℚ) / (a : ℚ) < 1 := (div_lt_one ha_pos).mpr hmod_lt
  have hvinv : v⁻¹ = (q : ℚ) / (a : ℚ) := inv_div (a : ℚ) (q : ℚ)
  have hdecomp : (q : ℚ) / (a : ℚ) = (r : ℚ) / (a : ℚ) + ((d : ℤ) : ℚ) :=
    div_eq_mod_div_add_floor ha
  have hfloor : ⌊v⁻¹⌋ = (d : ℤ) := by
    rw [hvinv, hdecomp, Int.floor_add_intCast]
    have h0 : ⌊(r : ℚ) / (a : ℚ)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hu0, hu1⟩
    omega
  rw [partDens_get_eq_stream_map, GenContFract.IntFractPair.stream_succ hfr_ne 0, hfr_v,
    GenContFract.IntFractPair.stream_zero]
  simp [GenContFract.IntFractPair.of, hfloor]

private theorem partDens_succ_rat_div {q a : ℕ} (ha : 1 ≤ a) (haq : a < q) (hmod : 1 ≤ q % a)
    (n : ℕ) :
    (GenContFract.of ((a : ℚ) / (q : ℚ))).partDens.get? (n + 1) =
      (GenContFract.of (((q % a : ℕ) : ℚ) / (a : ℚ))).partDens.get? n := by
  set v : ℚ := (a : ℚ) / (q : ℚ)
  set r : ℕ := q % a
  set u : ℚ := (r : ℚ) / (a : ℚ)
  have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have hlt : (a : ℚ) < (q : ℚ) := by exact_mod_cast haq
  have hq_pos : (0 : ℚ) < (q : ℚ) := lt_trans ha_pos hlt
  have hv0 : 0 < v := div_pos ha_pos hq_pos
  have hv1 : v < 1 := (div_lt_one hq_pos).mpr hlt
  have hfr_v : Int.fract v = v := Int.fract_eq_self.mpr ⟨le_of_lt hv0, hv1⟩
  have hfr_v_ne : Int.fract v ≠ 0 := by rw [hfr_v]; exact ne_of_gt hv0
  have hmod_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
  have hmod_lt : (r : ℚ) < (a : ℚ) := by exact_mod_cast Nat.mod_lt q (by omega)
  have hu0 : 0 < u := div_pos hmod_pos ha_pos
  have hu1 : u < 1 := (div_lt_one ha_pos).mpr hmod_lt
  have hfr_u : Int.fract u = u := Int.fract_eq_self.mpr ⟨le_of_lt hu0, hu1⟩
  have hfr_u_ne : Int.fract u ≠ 0 := by rw [hfr_u]; exact ne_of_gt hu0
  have hvinv : v⁻¹ = (q : ℚ) / (a : ℚ) := inv_div (a : ℚ) (q : ℚ)
  have hfr_vinv : Int.fract v⁻¹ = u := by
    rw [hvinv, div_eq_mod_div_add_floor ha, Int.fract_add_intCast]
    exact hfr_u
  have hfr_vinv_ne : Int.fract v⁻¹ ≠ 0 := by rw [hfr_vinv]; exact ne_of_gt hu0
  rw [partDens_get_eq_stream_map v (n + 1), partDens_get_eq_stream_map u n]
  congr 1
  rw [GenContFract.IntFractPair.stream_succ hfr_v_ne (n + 1), hfr_v,
    GenContFract.IntFractPair.stream_succ hfr_vinv_ne n, hfr_vinv,
    GenContFract.IntFractPair.stream_succ hfr_u_ne n, hfr_u]

private theorem exists_partDen_gt_of_euclid :
    ∀ (fuel x y M : ℕ), y < x → Nat.Coprime x y →
      euclidBadOrNotCoprime fuel x y M = true →
      ∃ n : ℕ, ∃ b : ℚ,
        (GenContFract.of ((y : ℚ) / (x : ℚ))).partDens.get? n = some b ∧ (M : ℚ) < b
  | 0, _, _, _, _, _, h => by simp [euclidBadOrNotCoprime] at h
  | fuel + 1, x, y, M, hyx, hcop, h => by
    unfold euclidBadOrNotCoprime at h
    by_cases hy0 : y = 0
    · subst hy0
      have hx1 : x = 1 := by simpa [Nat.Coprime] using hcop
      simp [hx1] at h
    · have hy1 : 1 ≤ y := by omega
      have hybeq : (y == 0) = false := beq_false_of_ne hy0
      rw [hybeq] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hdiv : M < x / y
      · set d : ℕ := x / y
        have hget : (GenContFract.of ((y : ℚ) / (x : ℚ))).partDens.get? 0 = some (d : ℚ) :=
          partDens_zero_rat_div hy1 hyx
        refine ⟨0, (d : ℚ), hget, ?_⟩
        exact_mod_cast hdiv
      · simp only [decide_eq_false hdiv, Bool.false_eq_true, ↓reduceIte] at h
        have hcop' : Nat.Coprime y (x % y) := by
          unfold Nat.Coprime at hcop ⊢
          rw [Nat.gcd_comm y (x % y), ← Nat.gcd_rec y x, Nat.gcd_comm y x]
          exact hcop
        have hrem_ne : x % y ≠ 0 := by
          intro h0
          rw [h0] at h hcop'
          have hy_eq : y = 1 := by simpa [Nat.Coprime] using hcop'
          cases fuel <;> simp [euclidBadOrNotCoprime, hy_eq] at h
        have hrem_lt : x % y < y := Nat.mod_lt x (by omega)
        obtain ⟨n, b, hget, hgt⟩ :=
          exists_partDen_gt_of_euclid fuel y (x % y) M hrem_lt hcop' h
        refine ⟨n + 1, b, ?_, hgt⟩
        rwa [partDens_succ_rat_div hy1 hyx (by omega) n]

/-- Soundness of `checkNotZarembaBounded`: kernel evaluation `checkNotZarembaBounded q M = true`
certifies `¬ ZarembaBounded q M`. -/
theorem not_zarembaBounded_of_check {q M : ℕ} (h : checkNotZarembaBounded q M = true) :
    ¬ ZarembaBounded q M := by
  unfold checkNotZarembaBounded at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨_, hall⟩
  rintro ⟨a, ha1, haq, hcop, hbnd⟩
  have ha_check := allBinary_sound 8 1 q a (fun a => euclidBadOrNotCoprime 16 q a M) hall ha1 haq
  obtain ⟨n, b, hget, hgt⟩ :=
    exists_partDen_gt_of_euclid 16 q a M haq hcop.symm ha_check
  have hle := hbnd n b hget
  linarith

/-- `q = 6` fails Hensley's bound `4` (`K(6) = 5`), so `6^1` is a genuine exception in `{6^n}`. -/
theorem not_zarembaBounded_six_four : ¬ ZarembaBounded 6 4 :=
  not_zarembaBounded_of_check rfl

/-- `q = 54 = 2 · 3^3` fails Hensley's bound `4` (`K(54) = 5`), witnessing the second genuine
exception `(a, b) = (1, 3)` in the two-parameter cone `2^a · 3^b` (`b ≤ 2 a + 4`). -/
theorem not_zarembaBounded_54_four : ¬ ZarembaBounded 54 4 :=
  not_zarembaBounded_of_check rfl

/-- `q = 150 = 2 · 3 · 5^2` fails Hensley's bound `4` (`K(150) = 5`), witnessing the third and
final classical Hensley exception `(a, b, c) = (1, 1, 2)` in the three-parameter `5`-smooth cone
`2^a · 3^b · 5^c` (`b + c ≤ 2 a + 4`, `b &&& c = 0`). -/
theorem not_zarembaBounded_150_four : ¬ ZarembaBounded 150 4 :=
  not_zarembaBounded_of_check rfl

/-- `q = 6^3 = 216` requires partial quotient `4` (`K(216) = 4`), proving `M = 4` is the optimal
uniform bound on `{6^n : n ≥ 2}`. -/
theorem not_zarembaBounded_216_three : ¬ ZarembaBounded (6 ^ 3) 3 :=
  not_zarembaBounded_of_check rfl

/-- `q = 20` requires partial quotient `4` (`K(20) = 4`), proving `M = 4` is the optimal uniform
bound on both `{20^n : n ≥ 1}` and `{2 · 10^n : n ≥ 0}`. -/
theorem not_zarembaBounded_twenty_three : ¬ ZarembaBounded 20 3 :=
  not_zarembaBounded_of_check rfl

end TruthMines.Results.ZarembaFourPowers
