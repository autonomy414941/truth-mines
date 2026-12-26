module

public import TruthMines.Results.CyclicAbelianPowers.RegimeSmallMed

/-!
# Large-Period Alternation, Regime 3 (`M ≥ 29`), and Master Four-Piece Deletion (`1 ≤ M ≤ 28`)

Completes the asymptotic period reduction for `buildG (tauIter t [false]) n s` (`t ≥ 6`, `n ≥ 280`,
`s < 24`, `n / 2 + 24 ≤ |τ^t(0)|`) across all periods `k / 2 < m ≤ k` (`k = n / 2 ≥ 140`,
`M := n - 2m`):

1. **Half-Period Elimination (`M = 0`)**: For even `n = 2k`, `(buildG W n s).count false` is always
   odd, ruling out `m = k`.
2. **Seam Cancellation & Strict Alternation (`M ≥ 1`, `m > k / 2`)**: Every block of length `m`
   must strictly cross either Seam 1 (`y < |L_pure|` and `|L_pure| + |μ| < y + m`) or Seam 2
   (`|L_pure| + |μ| < y < n < y + m`), alternating strictly across all six blocks.
3. **Three-Block Complementary Identity & Regime 3 (`M ≥ 29`)**: From any `S1 → S2 → S1` triple
   `(v₀, v₁, v₂)`, full-period complements yield `s₀` inside `L_pure` and `t₀` inside `w` of common
   length `M` satisfying `Δ(s₀) = Δ(t₀)` and `2 Δ(v₁) = Δ(G) - Δ(t₀)`. For `M ≥ 29`,
   `Δ(s₀) ≤ -1 < 1 ≤ Δ(t₀)` is an immediate contradiction.
4. **Regime 4 (`1 ≤ M ≤ 28`, Master Four-Piece Deletion)**: For `1 ≤ M ≤ 28`, `|Δ(t₀)| ≤ 12` gives
   `|Δ(u_j)| ≤ 7`, localizing all seven block cuts strictly inside the centered subwords `u` and
   `revComp u` of `w` and `L_pure`. Deleting the outer pieces `A, Ā, B, B̄` of equal length `d`
   reduces every block length by `2d` and every block zero-count by `d`, reducing Regime 4 to
   `AvoidsCyclicAbelianSixInRange` on the finite synthetic word `G_syn`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CyclicAbelianPowers

/-! ## Cyclic Rotation Invariance of `count false` and `delta`, and Half-Period `2m = n` -/

theorem cyclic_slice_count_false (g : List Bool) (y : Nat) (hy : y ≤ g.length) :
    (((g ++ g).drop y).take g.length).count false = g.count false := by
  have hsp : g ++ g = g.take y ++ (g.drop y ++ g.take y) ++ g.drop y := by
    have h1 : g = g.take y ++ g.drop y := (List.take_append_drop y g).symm
    have hc := congrArg₂ (· ++ ·) h1 h1
    simpa only [List.append_assoc] using hc
  have hty : (g.take y).length = y := List.length_take_of_le hy
  have hmid : (g.drop y ++ g.take y).length = g.length := by
    rw [List.length_append, List.length_drop, hty]; omega
  have hsl : (((g ++ g).drop y).take g.length) = g.drop y ++ g.take y := by
    have h1 := drop_take_mid (g.take y) (g.drop y ++ g.take y) (g.drop y) y g.length
      (by rw [hty]) (by rw [hty, hmid])
    rw [← hsp] at h1
    rw [h1, hty, Nat.sub_self, List.drop_zero, List.take_of_length_le (by rw [hmid])]
  rw [hsl, List.count_append]
  have hfull : g.count false = (g.take y).count false + (g.drop y).count false := by
    conv_lhs => rw [← List.take_append_drop y g, List.count_append]
  omega

theorem cyclic_slice_delta (g : List Bool) (y : Nat) (hy : y ≤ g.length) :
    delta (((g ++ g).drop y).take g.length) = delta g := by
  unfold delta
  rw [cyclic_slice_count_false g y hy]
  have hlen : (((g ++ g).drop y).take g.length).length = g.length := by simp; omega
  rw [hlen]

theorem buildG_even_count_odd (W : List Bool) (n s : Nat) (hn : 280 ≤ n)
    (hW : s + n / 2 ≤ W.length) (hev : n % 2 = 0) :
    (buildG W n s).count false % 2 = 1 := by
  unfold buildG
  dsimp only
  have hk : 140 ≤ n / 2 := by omega
  have hw_len : ((W.drop s).take (n / 2)).length = n / 2 := by simp; omega
  have hnot_odd : (n % (2 : Nat) == (1 : Nat)) = false := by rw [hev]; rfl
  simp only [hnot_odd, Bool.false_eq_true, ↓reduceIte]
  by_cases hkodd : ((n / 2) % 2 == 1) = true
  · simp only [hkodd, ↓reduceIte, List.count_append, count_false_revComp, hw_len]
    have hko : (n / 2) % 2 = 1 := beq_iff_eq.mp hkodd
    have hle : ((W.drop s).take (n / 2)).count false ≤ n / 2 :=
      Nat.le_trans List.count_le_length (by rw [hw_len])
    omega
  · simp only [hkodd, Bool.false_eq_true, ↓reduceIte, List.count_append]
    have hke : (n / 2) % 2 = 0 := by
      have hne : (n / 2) % 2 ≠ 1 := fun he => by simp [he] at hkodd
      omega
    set w := (W.drop s).take (n / 2)
    have hw_ne : 0 < w.length := by omega
    have hw_cons : w = [w.headD false] ++ w.drop 1 := by
      cases hwc : w with
      | nil => simp [hwc] at hw_ne
      | cons b bs => rfl
    have htake_rc : (revComp w).take (n / 2 - 1) = revComp (w.drop 1) := by
      have ht := revComp_take_eq_revComp_drop w (n / 2 - 1) (by omega)
      rw [hw_len] at ht
      have hsub : n / 2 - (n / 2 - 1) = 1 := by omega
      rwa [hsub] at ht
    rw [htake_rc, count_false_revComp]
    have hwd_len : (w.drop 1).length = n / 2 - 1 := by simp [hw_len]
    rw [hwd_len]
    have hwd_le : (w.drop 1).count false ≤ n / 2 - 1 := by
      rw [← hwd_len]; exact List.count_le_length
    have hwc : w.count false = [w.headD false].count false + (w.drop 1).count false := by
      conv_lhs => rw [hw_cons, List.count_append]
    rw [hwc]
    cases w.headD false
    · have hc0 : [false].count false = 1 := rfl; rw [hc0]; omega
    · have hc1 : [true].count false = 0 := rfl; rw [hc1]; omega

theorem buildG_delta_abs_le_two (W : List Bool) (n s : Nat) (hn : 280 ≤ n)
    (hW : s + n / 2 ≤ W.length) :
    (-2 : Int) ≤ delta (buildG W n s) ∧ delta (buildG W n s) ≤ 2 := by
  unfold buildG
  dsimp only
  have hk : 140 ≤ n / 2 := by omega
  set w := (W.drop s).take (n / 2)
  have hw_len : w.length = n / 2 := by simp [w]; omega
  by_cases h1 : (n % 2 == 1) = true
  · simp only [h1, ↓reduceIte, delta_append, delta_revComp]
    have hd0 : delta [false] = 1 := rfl
    rw [hd0]; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : ((n / 2) % 2 == 1) = true
    · simp only [h2, ↓reduceIte, delta_append, delta_revComp]
      omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have hw_ne : 0 < w.length := by omega
      have hw_cons : w = [w.headD false] ++ w.drop 1 := by
        cases hwc : w with
        | nil => simp [hwc] at hw_ne
        | cons b bs => rfl
      have htake_rc : (revComp w).take (n / 2 - 1) = revComp (w.drop 1) := by
        have ht := revComp_take_eq_revComp_drop w (n / 2 - 1) (by omega)
        rw [hw_len] at ht
        have hsub : n / 2 - (n / 2 - 1) = 1 := by omega
        rwa [hsub] at ht
      have hd_eq : delta ((revComp w).take (n / 2 - 1) ++ [w.headD false] ++ w) =
          2 * delta [w.headD false] := by
        have hrew : (revComp w).take (n / 2 - 1) ++ [w.headD false] ++ w =
            revComp (w.drop 1) ++ [w.headD false] ++ ([w.headD false] ++ w.drop 1) := by
          rw [htake_rc]; exact congrArg ((revComp (w.drop 1) ++ [w.headD false]) ++ ·) hw_cons
        rw [hrew]
        simp only [delta_append, delta_revComp]
        omega
      rw [hd_eq]
      cases w.headD false
      · have hd : delta [false] = 1 := rfl; rw [hd]; omega
      · have hd : delta [true] = -1 := rfl; rw [hd]; omega

theorem no_half_period_even {W : List Bool} {n s : Nat} (hn : 280 ≤ n)
    (hW : s + n / 2 ≤ W.length) (hev : n % 2 = 0) :
    AvoidsCyclicAbelianSixInRange (n / 2) (n / 2) (buildG W n s) := by
  set g := buildG W n s
  have hg_len : g.length = n := buildG_length W n s (by omega) hW
  set k := n / 2
  have hn2k : n = 2 * k := by omega
  intro m hmlo hmhi st hst_g hall
  have hmk : m = k := by omega
  subst hmk
  have hst : st < n := by rwa [← hg_len]
  set g4 := (g ++ g) ++ (g ++ g)
  have hb0 : ((g4.drop st).take k) = ((g ++ g).drop st).take k := by
    simpa [g4] using drop_take_mid ([] : List Bool) (g ++ g) (g ++ g) st k (by simp)
      (by simp [hg_len]; omega)
  have hb1 : ((g4.drop (st + k)).take k) = ((g ++ g).drop (st + k)).take k := by
    simpa [g4] using drop_take_mid ([] : List Bool) (g ++ g) (g ++ g) (st + k) k (by simp)
      (by simp [hg_len]; omega)
  have hrot : ((g ++ g).drop st).take g.length =
      ((g ++ g).drop st).take k ++ ((g ++ g).drop (st + k)).take k := by
    rw [hg_len, hn2k]
    have h2 : 2 * k = k + k := by omega
    rw [h2]
    have hsp : (g ++ g).drop st =
        (((g ++ g).drop st).take k) ++ (((g ++ g).drop st).drop k) :=
      (List.take_append_drop k _).symm
    conv_lhs => rw [hsp, List.take_append]
    have htk : (((g ++ g).drop st).take k).length = k := by simp [hg_len]; omega
    rw [htk, List.take_of_length_le (by rw [htk]; omega), List.drop_drop]
    have hkk : k + k - k = k := by omega
    rw [hkk]
  have hcnt_rot := cyclic_slice_count_false g st (by omega)
  rw [hrot, List.count_append] at hcnt_rot
  have heq1 := hall 1 (by decide)
  simp only [Nat.one_mul] at heq1
  rw [hb1, hb0] at heq1
  have hodd := buildG_even_count_odd W n s hn hW hev
  change g.count false % 2 = 1 at hodd
  omega

/-! ## Seam-1 and Seam-2 Block Cancellation Lemmas -/

theorem seam2_cancellation {t : Nat} (ht : 5 ≤ t) {w : List Bool}
    (hw_sub : IsSubword w (tauIter t [false]))
    (aR bL : Nat) (haR : aR ≤ w.length) (hbL : bL ≤ w.length) :
    let u := (w.drop (w.length - aR)) ++ revComp (w.drop (w.length - bL))
    (bL ≤ aR → (-3 : Int) ≤ delta u ∧ (delta u ≤ 7 → aR - bL ≤ 85)) ∧
    (aR < bL → delta u ≤ 3 ∧ ((-7 : Int) ≤ delta u → bL - aR ≤ 85)) := by
  dsimp only
  refine ⟨fun hle => ?_, fun hlt => ?_⟩
  · have hsplit : w.drop (w.length - aR) =
        ((w.drop (w.length - aR)).take (aR - bL)) ++ w.drop (w.length - bL) := by
      conv_lhs => rw [← List.take_append_drop (aR - bL) (w.drop (w.length - aR))]
      rw [List.drop_drop]
      have hidx : (w.length - aR) + (aR - bL) = w.length - bL := by omega
      rw [hidx]
    set rem := (w.drop (w.length - aR)).take (aR - bL)
    have hrem_len : rem.length = aR - bL := by simp [rem]; omega
    have hrem_sub : IsSubword rem (tauIter t [false]) :=
      (isSubword_drop_take w (w.length - aR) (aR - bL) (by omega)).trans hw_sub
    have hdu : delta ((w.drop (w.length - aR)) ++ revComp (w.drop (w.length - bL))) =
        delta rem := by
      rw [hsplit, List.append_assoc, delta_append, delta_append, delta_revComp]
      omega
    rw [hdu]
    refine ⟨tauIter_factor_delta_ge_neg_three ht hrem_sub, fun hd7 => ?_⟩
    by_contra hgt
    have h10 := tauIter_factor_delta_ge_ten ht hrem_sub (by omega)
    omega
  · have hsplit : w.drop (w.length - bL) =
        ((w.drop (w.length - bL)).take (bL - aR)) ++ w.drop (w.length - aR) := by
      conv_lhs => rw [← List.take_append_drop (bL - aR) (w.drop (w.length - bL))]
      rw [List.drop_drop]
      have hidx : (w.length - bL) + (bL - aR) = w.length - aR := by omega
      rw [hidx]
    set rem := (w.drop (w.length - bL)).take (bL - aR)
    have hrem_len : rem.length = bL - aR := by simp [rem]; omega
    have hrem_sub : IsSubword rem (tauIter t [false]) :=
      (isSubword_drop_take w (w.length - bL) (bL - aR) (by omega)).trans hw_sub
    have hdu : delta ((w.drop (w.length - aR)) ++ revComp (w.drop (w.length - bL))) =
        - delta rem := by
      rw [hsplit, revComp_append, ← List.append_assoc, delta_append, delta_append, delta_revComp,
        delta_revComp]
      omega
    rw [hdu]
    have hge := tauIter_factor_delta_ge_neg_three ht hrem_sub
    refine ⟨by omega, fun hd7 => ?_⟩
    by_contra hgt
    have h10 := tauIter_factor_delta_ge_ten ht hrem_sub (by omega)
    omega

theorem seam1_cancellation_sym {t : Nat} (ht : 5 ≤ t) {w mu : List Bool}
    (hw_sub : IsSubword w (tauIter t [false])) (hmu : (-2 : Int) ≤ delta mu ∧ delta mu ≤ 2)
    (aL bR : Nat) (haL : aL ≤ w.length) (hbR : bR ≤ w.length) :
    let u := revComp (w.take aL) ++ mu ++ (w.take bR)
    (aL ≤ bR → delta mu - 3 ≤ delta u ∧ ((-7 : Int) ≤ delta u ∧ delta u ≤ 7 → bR - aL ≤ 85)) ∧
    (bR < aL → delta u ≤ delta mu + 3 ∧ ((-7 : Int) ≤ delta u ∧ delta u ≤ 7 → aL - bR ≤ 85)) := by
  dsimp only
  refine ⟨fun hle => ?_, fun hlt => ?_⟩
  · have hsplit : w.take bR = w.take aL ++ ((w.drop aL).take (bR - aL)) := by
      conv_lhs => rw [← List.take_append_drop aL w, List.take_append]
      have hta : (w.take aL).length = aL := List.length_take_of_le haL
      rw [hta, List.take_of_length_le (by rw [hta]; exact hle)]
    set rem := (w.drop aL).take (bR - aL)
    have hrem_len : rem.length = bR - aL := by simp [rem]; omega
    have hrem_sub : IsSubword rem (tauIter t [false]) :=
      (isSubword_drop_take w aL (bR - aL) (by omega)).trans hw_sub
    have hdu : delta (revComp (w.take aL) ++ mu ++ (w.take bR)) = delta mu + delta rem := by
      rw [hsplit, delta_append, delta_append, delta_append, delta_revComp]
      omega
    rw [hdu]
    have hge := tauIter_factor_delta_ge_neg_three ht hrem_sub
    refine ⟨by omega, fun ⟨_, hdhi⟩ => ?_⟩
    by_contra hgt
    have h10 := tauIter_factor_delta_ge_ten ht hrem_sub (by omega)
    omega
  · have hsplit : w.take aL = w.take bR ++ ((w.drop bR).take (aL - bR)) := by
      conv_lhs => rw [← List.take_append_drop bR w, List.take_append]
      have htb : (w.take bR).length = bR := List.length_take_of_le hbR
      rw [htb, List.take_of_length_le (by rw [htb]; omega)]
    set rem := (w.drop bR).take (aL - bR)
    have hrem_len : rem.length = aL - bR := by simp [rem]; omega
    have hrem_sub : IsSubword rem (tauIter t [false]) :=
      (isSubword_drop_take w bR (aL - bR) (by omega)).trans hw_sub
    have hdu : delta (revComp (w.take aL) ++ mu ++ (w.take bR)) = delta mu - delta rem := by
      rw [hsplit, revComp_append]
      simp only [delta_append, delta_revComp]
      omega
    rw [hdu]
    have hge := tauIter_factor_delta_ge_neg_three ht hrem_sub
    refine ⟨by omega, fun ⟨hdlo, _⟩ => ?_⟩
    by_contra hgt
    have h10 := tauIter_factor_delta_ge_ten ht hrem_sub (by omega)
    omega

/-! ## Block Extraction in `g ++ g` and Unified Bounds -/

theorem g2_slice_strict_s1 (Lp mu w : List Bool) (y m : Nat)
    (hy : y < Lp.length) (hhi1 : Lp.length + mu.length < y + m)
    (hhi2 : y + m ≤ Lp.length + mu.length + w.length) :
    ((((Lp ++ mu ++ w) ++ (Lp ++ mu ++ w)).drop y).take m) =
      (Lp.drop y) ++ mu ++ (w.take (y + m - (Lp.length + mu.length))) := by
  set bR := y + m - (Lp.length + mu.length)
  have hbR : bR ≤ w.length := by omega
  set g := Lp ++ mu ++ w
  have hsp : g ++ g = (Lp.take y) ++ ((Lp.drop y) ++ mu ++ (w.take bR)) ++ ((w.drop bR) ++ g) := by
    have hfirst : Lp ++ mu ++ w =
        (Lp.take y ++ Lp.drop y) ++ mu ++ (w.take bR ++ w.drop bR) := by
      conv_lhs => rw [← List.take_append_drop y Lp, ← List.take_append_drop bR w]
    have hc := congrArg₂ (· ++ ·) hfirst (@rfl _ g)
    simpa only [g, List.append_assoc] using hc
  have htl : (Lp.take y).length = y := List.length_take_of_le (by omega)
  have hml : ((Lp.drop y) ++ mu ++ (w.take bR)).length = m := by
    rw [List.length_append, List.length_append, List.length_drop, List.length_take_of_le hbR]
    omega
  rw [hsp, drop_take_mid (Lp.take y) ((Lp.drop y) ++ mu ++ (w.take bR)) _ y m
    (by rw [htl]) (by rw [htl, hml])]
  rw [htl, Nat.sub_self, List.drop_zero, List.take_of_length_le (by rw [hml])]

theorem g2_slice_strict_s2 (Lp mu w : List Bool) (y m : Nat)
    (hlo : Lp.length + mu.length < y) (hy : y < Lp.length + mu.length + w.length)
    (hhi1 : Lp.length + mu.length + w.length < y + m)
    (hhi2 : y + m ≤ Lp.length + mu.length + w.length + Lp.length) :
    ((((Lp ++ mu ++ w) ++ (Lp ++ mu ++ w)).drop y).take m) =
      (w.drop (y - (Lp.length + mu.length))) ++
        (Lp.take (y + m - (Lp.length + mu.length + w.length))) := by
  set n := Lp.length + mu.length + w.length
  set wIdx := y - (Lp.length + mu.length)
  set bL := y + m - n
  have hwIdx : wIdx < w.length := by omega
  have hbL : bL ≤ Lp.length := by omega
  have hsp : (Lp ++ mu ++ w) ++ (Lp ++ mu ++ w) =
      (Lp ++ mu ++ w.take wIdx) ++ (w.drop wIdx ++ Lp.take bL) ++ (Lp.drop bL ++ mu ++ w) := by
    have hfirst : Lp ++ mu ++ w = Lp ++ mu ++ (w.take wIdx ++ w.drop wIdx) := by
      conv_lhs => rw [← List.take_append_drop wIdx w]
    have hsecond : Lp ++ mu ++ w = (Lp.take bL ++ Lp.drop bL) ++ mu ++ w := by
      conv_lhs => rw [← List.take_append_drop bL Lp]
    have hc := congrArg₂ (· ++ ·) hfirst hsecond
    simpa only [List.append_assoc] using hc
  have htl : (Lp ++ mu ++ w.take wIdx).length = y := by
    rw [List.length_append, List.length_append, List.length_take_of_le (by omega)]
    omega
  have hml : (w.drop wIdx ++ Lp.take bL).length = m := by
    rw [List.length_append, List.length_drop, List.length_take_of_le hbL]
    omega
  rw [hsp, drop_take_mid (Lp ++ mu ++ w.take wIdx) (w.drop wIdx ++ Lp.take bL) _ y m
    (by rw [htl]) (by rw [htl, hml])]
  rw [htl, Nat.sub_self, List.drop_zero, List.take_of_length_le (by rw [hml])]

theorem buildG_seam1_block_bounds {t n s : Nat} (ht : 6 ≤ t) (hn : 280 ≤ n)
    {W : List Bool} (hW_eq : W = tauIter t [false])
    (hW : s + n / 2 ≤ W.length) (y m : Nat)
    (hy : y < (buildGLPure W n s).length)
    (hhi1 : (buildGLPure W n s).length + (buildGMid W n s).length < y + m)
    (hhi2 : y + m ≤ n) :
    let Lp := buildGLPure W n s
    let mu := buildGMid W n s
    let w := buildGRPure W n s
    let g := buildG W n s
    let u := ((g ++ g).drop y).take m
    let aL := Lp.length - y
    let bR := y + m - (Lp.length + mu.length)
    let dw0 : Int := if w.headD false then -1 else 1
    ((-7 : Int) ≤ delta u ∧ delta u ≤ 7 → aL ≤ bR + 86 ∧ bR ≤ aL + 86) ∧
    (if n % 2 == 1 then
       (aL ≤ bR → (-2 : Int) ≤ delta u) ∧ (bR < aL → delta u ≤ 4)
     else if (n / 2) % 2 == 1 then
       (aL ≤ bR → (-3 : Int) ≤ delta u) ∧ (bR < aL → delta u ≤ 3)
     else
       (aL ≤ bR - 1 → 2 * dw0 - 3 ≤ delta u) ∧ (bR - 1 < aL → delta u ≤ 2 * dw0 + 3)) := by
  dsimp only
  have hk : 140 ≤ n / 2 := by omega
  have hw_len : (buildGRPure W n s).length = n / 2 := by simp [buildGRPure]; omega
  have hw_sub : IsSubword (buildGRPure W n s) (tauIter t [false]) := by
    rw [← hW_eq]; exact isSubword_drop_take W s (n / 2) hW
  have hg_len : (buildG W n s).length = n := buildG_length W n s (by omega) hW
  have hg_parts : buildG W n s = buildGLPure W n s ++ buildGMid W n s ++ buildGRPure W n s :=
    buildG_eq_parts W n s
  have hsum : (buildGLPure W n s).length + (buildGMid W n s).length + (buildGRPure W n s).length = n := by
    rw [hg_parts] at hg_len
    simpa [List.length_append, Nat.add_assoc] using hg_len
  set aL := (buildGLPure W n s).length - y
  set bR := y + m - ((buildGLPure W n s).length + (buildGMid W n s).length)
  have hbR_pos : 1 ≤ bR := by omega
  have hbR_le : bR ≤ n / 2 := by omega
  have hsl : (((buildG W n s ++ buildG W n s).drop y).take m) =
      ((buildGLPure W n s).drop y) ++ buildGMid W n s ++ ((buildGRPure W n s).take bR) := by
    rw [hg_parts]
    exact g2_slice_strict_s1 _ _ _ y m hy hhi1 (by omega)
  rw [hsl]
  by_cases hodd : (n % 2 == 1) = true
  · simp only [hodd, ↓reduceIte]
    have hLp_eq : buildGLPure W n s = revComp (buildGRPure W n s) := by
      unfold buildGLPure buildGRPure; simp [hodd]
    have hmu_eq : buildGMid W n s = [false] := by
      unfold buildGMid; simp [hodd]
    have haL_le : aL ≤ (buildGRPure W n s).length := by
      have hl : (buildGLPure W n s).length = (buildGRPure W n s).length := by simp [hLp_eq]
      dsimp [aL]; omega
    have hdrop : (buildGLPure W n s).drop y = revComp ((buildGRPure W n s).take aL) := by
      have hy_eq : y = (buildGRPure W n s).length - aL := by
        have hl : (buildGLPure W n s).length = (buildGRPure W n s).length := by simp [hLp_eq]
        dsimp [aL]; omega
      rw [hLp_eq, hy_eq, revComp_drop_eq_revComp_take _ aL haL_le]
    rw [hdrop, hmu_eq]
    have hdmu : delta [false] = 1 := rfl
    have hc := seam1_cancellation_sym (by omega) hw_sub (mu := [false]) (by rw [hdmu]; omega)
      aL bR haL_le (by omega)
    dsimp only at hc
    rw [hdmu] at hc
    refine ⟨fun h7 => ?_, fun hle => (hc.1 hle).1, fun hlt => (hc.2 hlt).1⟩
    by_cases hle : aL ≤ bR
    · have := (hc.1 hle).2 h7; omega
    · have := (hc.2 (by omega)).2 h7; omega
  · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
    by_cases hkodd : ((n / 2) % 2 == 1) = true
    · simp only [hkodd, ↓reduceIte]
      have hLp_eq : buildGLPure W n s = revComp (buildGRPure W n s) := by
        unfold buildGLPure buildGRPure; simp [hodd, hkodd]
      have hmu_eq : buildGMid W n s = [] := by
        unfold buildGMid; simp [hodd, hkodd]
      have haL_le : aL ≤ (buildGRPure W n s).length := by
        have hl : (buildGLPure W n s).length = (buildGRPure W n s).length := by simp [hLp_eq]
        dsimp [aL]; omega
      have hdrop : (buildGLPure W n s).drop y = revComp ((buildGRPure W n s).take aL) := by
        have hy_eq : y = (buildGRPure W n s).length - aL := by
          have hl : (buildGLPure W n s).length = (buildGRPure W n s).length := by simp [hLp_eq]
          dsimp [aL]; omega
        rw [hLp_eq, hy_eq, revComp_drop_eq_revComp_take _ aL haL_le]
      rw [hdrop, hmu_eq]
      have hdmu : delta [] = 0 := rfl
      have hc := seam1_cancellation_sym (by omega) hw_sub (mu := []) (by rw [hdmu]; omega)
        aL bR haL_le (by omega)
      dsimp only at hc
      rw [hdmu] at hc
      refine ⟨fun h7 => ?_, fun hle => by have := (hc.1 hle).1; omega,
        fun hlt => by have := (hc.2 hlt).1; omega⟩
      by_cases hle : aL ≤ bR
      · have := (hc.1 hle).2 h7; omega
      · have := (hc.2 (by omega)).2 h7; omega
    · simp only [hkodd, Bool.false_eq_true, ↓reduceIte]
      set w := buildGRPure W n s
      set w0 := w.headD false
      set w1 := w.drop 1
      have hw1_len : w1.length = n / 2 - 1 := by simp [w1, hw_len]
      have hw1_sub : IsSubword w1 (tauIter t [false]) :=
        (isSubword_drop 1 (by omega) (isSubword_refl w)).trans hw_sub
      have hw_cons : w = w0 :: w1 := by
        have hw_ne : 0 < w.length := by omega
        cases hw_c : w with
        | nil => simp [hw_c] at hw_ne
        | cons b bs =>
            have hb : b = w0 := by simp [w0, hw_c]
            have hbs : bs = w1 := by simp [w1, hw_c]
            rw [hb, hbs]
      have hLp_eq : buildGLPure W n s = revComp w1 := by
        have h1 : buildGLPure W n s = (revComp w).take (n / 2 - 1) := by
          unfold buildGLPure; simp [hodd, hkodd, w, buildGRPure]
        have ht := revComp_take_eq_revComp_drop w (n / 2 - 1) (by omega)
        rw [hw_len] at ht
        have hsub : n / 2 - (n / 2 - 1) = 1 := by omega
        rw [hsub] at ht
        rw [h1, ht]
      have hmu_eq : buildGMid W n s = [w0] := by
        unfold buildGMid; simp [hodd, hkodd, w0, w, buildGRPure]
      have haL_le : aL ≤ w1.length := by
        have hl : (buildGLPure W n s).length = w1.length := by simp [hLp_eq]
        dsimp [aL]; omega
      have hdrop : (buildGLPure W n s).drop y = revComp (w1.take aL) := by
        have hy_eq : y = w1.length - aL := by
          have hl : (buildGLPure W n s).length = w1.length := by simp [hLp_eq]
          dsimp [aL]; omega
        rw [hLp_eq, hy_eq, revComp_drop_eq_revComp_take w1 aL haL_le]
      have hwtake : w.take bR = [w0] ++ w1.take (bR - 1) := by
        have hbR_eq : bR = (bR - 1) + 1 := by omega
        conv_lhs => rw [hw_cons, hbR_eq, List.take_succ_cons]
        rfl
      have hrew : ((buildGLPure W n s).drop y) ++ buildGMid W n s ++ (w.take bR) =
          revComp (w1.take aL) ++ [w0, w0] ++ (w1.take (bR - 1)) := by
        rw [hdrop, hmu_eq, hwtake]
        simp [List.append_assoc]
      rw [hrew]
      set dw0 : Int := if w0 then -1 else 1
      have hd2 : delta [w0, w0] = 2 * dw0 := by dsimp [dw0]; cases w0 <;> rfl
      have hd2_bounds : (-2 : Int) ≤ delta [w0, w0] ∧ delta [w0, w0] ≤ 2 := by
        rw [hd2]; dsimp [dw0]; cases w0 <;> omega
      have hc := seam1_cancellation_sym (by omega) hw1_sub hd2_bounds aL (bR - 1) haL_le
        (by omega)
      dsimp only at hc
      rw [hd2] at hc
      refine ⟨fun h7 => ?_, fun hle => (hc.1 hle).1, fun hlt => (hc.2 hlt).1⟩
      by_cases hle : aL ≤ bR - 1
      · have := (hc.1 hle).2 h7; omega
      · have := (hc.2 (by omega)).2 h7; omega

theorem buildG_seam2_block_bounds {t n s : Nat} (ht : 6 ≤ t) (hn : 280 ≤ n)
    {W : List Bool} (hW_eq : W = tauIter t [false])
    (hW : s + n / 2 ≤ W.length) (y m : Nat)
    (hlo : (buildGLPure W n s).length + (buildGMid W n s).length < y)
    (hy : y < n) (hhi1 : n < y + m)
    (hhi2 : y + m ≤ n + (buildGLPure W n s).length) :
    let g := buildG W n s
    let u := ((g ++ g).drop y).take m
    let aR := n - y
    let bL := y + m - n
    ((-7 : Int) ≤ delta u ∧ delta u ≤ 7 → aR ≤ bL + 85 ∧ bL ≤ aR + 85) ∧
    (bL ≤ aR → (-3 : Int) ≤ delta u) ∧
    (aR < bL → delta u ≤ 3) := by
  dsimp only
  have hk : 140 ≤ n / 2 := by omega
  have hw_len : (buildGRPure W n s).length = n / 2 := by simp [buildGRPure]; omega
  have hw_sub : IsSubword (buildGRPure W n s) (tauIter t [false]) := by
    rw [← hW_eq]; exact isSubword_drop_take W s (n / 2) hW
  have hg_len : (buildG W n s).length = n := buildG_length W n s (by omega) hW
  have hg_parts : buildG W n s = buildGLPure W n s ++ buildGMid W n s ++ buildGRPure W n s :=
    buildG_eq_parts W n s
  have hsum : (buildGLPure W n s).length + (buildGMid W n s).length + (buildGRPure W n s).length = n := by
    rw [hg_parts] at hg_len
    simpa [List.length_append, Nat.add_assoc] using hg_len
  set aR := n - y
  set bL := y + m - n
  have haR_le : aR ≤ (buildGRPure W n s).length := by omega
  have hbL_le_Lp : bL ≤ (buildGLPure W n s).length := by omega
  have hLp_le_w : (buildGLPure W n s).length ≤ (buildGRPure W n s).length := by
    unfold buildGLPure buildGRPure; dsimp only
    split
    · simp
    · split
      · simp
      · simp
  have hbL_le : bL ≤ (buildGRPure W n s).length := Nat.le_trans hbL_le_Lp hLp_le_w
  have hsl : (((buildG W n s ++ buildG W n s).drop y).take m) =
      ((buildGRPure W n s).drop ((buildGRPure W n s).length - aR)) ++
        revComp ((buildGRPure W n s).drop ((buildGRPure W n s).length - bL)) := by
    rw [hg_parts]
    have hs2 := g2_slice_strict_s2 (buildGLPure W n s) (buildGMid W n s) (buildGRPure W n s)
      y m hlo (by omega) (by omega) (by omega)
    have hidx : y - ((buildGLPure W n s).length + (buildGMid W n s).length) =
        (buildGRPure W n s).length - aR := by omega
    rw [hsum, hidx] at hs2
    rw [hs2]
    congr 1
    have hrt := revComp_take_eq_revComp_drop (buildGRPure W n s) bL hbL_le
    have hLp_take : (buildGLPure W n s).take bL = (revComp (buildGRPure W n s)).take bL := by
      unfold buildGLPure at hbL_le_Lp ⊢
      unfold buildGRPure
      dsimp only at hbL_le_Lp ⊢
      by_cases h1 : (n % 2 == 1) = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hbL_le_Lp ⊢
        by_cases h2 : ((n / 2) % 2 == 1) = true
        · simp [h2]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte, List.take_take] at hbL_le_Lp ⊢
          have hlt : (List.take (n / 2 - 1) (revComp ((W.drop s).take (n / 2)))).length = n / 2 - 1 := by
            simp; omega
          have hm : min bL (n / 2 - 1) = bL := by omega
          rw [hm]
    dsimp [bL] at hLp_take hrt
    rw [hLp_take, hrt]
  rw [hsl]
  have hc := seam2_cancellation (by omega) hw_sub aR bL haR_le hbL_le
  dsimp only at hc
  refine ⟨fun h7 => ?_, fun hle => (hc.1 hle).1, fun hlt => (hc.2 hlt).1⟩
  by_cases hle : bL ≤ aR
  · have := (hc.1 hle).2 h7.2; omega
  · have := (hc.2 (by omega)).2 h7.1; omega

theorem buildG_noncrossing_bounds {t n s : Nat} (ht : 6 ≤ t) (hn : 280 ≤ n)
    {W : List Bool} (hW_eq : W = tauIter t [false])
    (hW : s + n / 2 ≤ W.length) (y m : Nat) (hm : 65 ≤ m) :
    let Lp := buildGLPure W n s
    let mu := buildGMid W n s
    let w := buildGRPure W n s
    let g := buildG W n s
    let u := ((g ++ g).drop y).take m
    let dw0 : Int := if w.headD false then -1 else 1
    (y + m ≤ Lp.length → delta u ≤ -6) ∧
    (y < Lp.length ∧ y + m = Lp.length + mu.length →
      delta u ≤ -5 ∧ ((n % 2 == 1) = false → ((n / 2) % 2 == 1) = false → delta u ≤ -6 + dw0)) ∧
    (y = Lp.length ∧ y + m ≤ n ∧ mu.length = 1 →
      5 ≤ delta u ∧ ((n % 2 == 1) = false → ((n / 2) % 2 == 1) = false → 6 + dw0 ≤ delta u)) ∧
    (Lp.length + mu.length ≤ y ∧ y + m ≤ n → 6 ≤ delta u) := by
  dsimp only
  have hk : 140 ≤ n / 2 := by omega
  set Lp := buildGLPure W n s
  set mu := buildGMid W n s
  set w := buildGRPure W n s
  have hmu_le : mu.length ≤ 1 := by
    dsimp [mu]; unfold buildGMid; dsimp only
    split
    · simp
    · split <;> simp
  have hw_len : w.length = n / 2 := by simp [w, buildGRPure]; omega
  have hw_sub : IsSubword w (tauIter t [false]) := by
    rw [← hW_eq]; exact isSubword_drop_take W s (n / 2) hW
  have hLp_sub : IsSubword Lp (revComp w) := by
    dsimp [Lp, w]; unfold buildGLPure buildGRPure; dsimp only
    split
    · exact isSubword_refl _
    · split
      · exact isSubword_refl _
      · exact isSubword_take (n / 2 - 1) (by simp; omega) (isSubword_refl _)
  have hg_len : (buildG W n s).length = n := buildG_length W n s (by omega) hW
  have hg_parts : buildG W n s = Lp ++ mu ++ w := buildG_eq_parts W n s
  have hsum : Lp.length + mu.length + w.length = n := by
    rw [hg_parts] at hg_len
    simpa [List.length_append, Nat.add_assoc] using hg_len
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hle
    have hg2 : buildG W n s ++ buildG W n s = ([] : List Bool) ++ Lp ++ (mu ++ w ++ buildG W n s) := by
      conv_lhs => lhs; rw [hg_parts]
      simp [List.append_assoc]
    rw [hg2, drop_take_mid [] Lp _ y m (by simp) (by simpa using hle)]
    simp only [List.length_nil, Nat.sub_zero]
    have hsub1 := (isSubword_drop_take Lp y m hle).trans hLp_sub
    have hlen_m : ((Lp.drop y).take m).length = m := List.length_take_of_le (by simp; omega)
    exact revComp_factor_delta_le_neg_six (by omega) hw_sub hsub1 (by rw [hlen_m]; omega)
  · rintro ⟨hy, heq⟩
    have hg2 : buildG W n s ++ buildG W n s =
        (Lp.take y) ++ ((Lp.drop y) ++ mu) ++ (w ++ buildG W n s) := by
      have hfirst : Lp ++ mu ++ w = (Lp.take y ++ Lp.drop y) ++ mu ++ w := by
        conv_lhs => rw [← List.take_append_drop y Lp]
      have hc := congrArg₂ (· ++ ·) hfirst (@rfl _ (buildG W n s))
      rw [hg_parts] at hc ⊢
      simpa only [List.append_assoc] using hc
    have htl : (Lp.take y).length = y := List.length_take_of_le (by omega)
    have hml : ((Lp.drop y) ++ mu).length = m := by
      rw [List.length_append, List.length_drop]; omega
    have hsl : (((buildG W n s ++ buildG W n s).drop y).take m) = (Lp.drop y) ++ mu := by
      rw [hg2, drop_take_mid (Lp.take y) ((Lp.drop y) ++ mu) _ y m (by rw [htl]) (by rw [htl, hml])]
      rw [htl, Nat.sub_self, List.drop_zero, List.take_of_length_le (by rw [hml])]
    rw [hsl, delta_append]
    have hsub1 : IsSubword (Lp.drop y) (revComp w) :=
      (isSubword_drop y (by omega) (isSubword_refl Lp)).trans hLp_sub
    have hdl_ge : 64 ≤ (Lp.drop y).length := by rw [List.length_drop]; omega
    have hdL : delta (Lp.drop y) ≤ -6 :=
      revComp_factor_delta_le_neg_six (by omega) hw_sub hsub1 hdl_ge
    have hdmu_gen : (-1 : Int) ≤ delta mu ∧ delta mu ≤ 1 := by
      dsimp [mu]; unfold buildGMid; dsimp only
      split
      · exact ⟨by decide, by decide⟩
      · split
        · exact ⟨by decide, by decide⟩
        · cases ((W.drop s).take (n / 2)).headD false <;> exact ⟨by decide, by decide⟩
    refine ⟨by omega, fun hno hko => ?_⟩
    have hmu_eq : mu = [w.headD false] := by
      dsimp [mu, w]; unfold buildGMid buildGRPure; simp [hno, hko]
    rw [hmu_eq]
    cases hhd : w.headD false
    · have hd : delta [false] = 1 := rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hd]; omega
    · have hd : delta [true] = -1 := rfl
      simp only [↓reduceIte, hd]; omega
  · rintro ⟨hy_eq, hhi, hmu1⟩
    have hwm1 : m - 1 ≤ w.length := by omega
    have hg2 : buildG W n s ++ buildG W n s =
        Lp ++ (mu ++ w.take (m - 1)) ++ (w.drop (m - 1) ++ buildG W n s) := by
      have hfirst : Lp ++ mu ++ w = Lp ++ mu ++ (w.take (m - 1) ++ w.drop (m - 1)) := by
        conv_lhs => rw [← List.take_append_drop (m - 1) w]
      have hc := congrArg₂ (· ++ ·) hfirst (@rfl _ (buildG W n s))
      rw [hg_parts] at hc ⊢
      simpa only [List.append_assoc] using hc
    have hml : (mu ++ w.take (m - 1)).length = m := by
      rw [List.length_append, List.length_take_of_le hwm1]; omega
    have hsl : (((buildG W n s ++ buildG W n s).drop y).take m) =
        mu ++ w.take (m - 1) := by
      rw [hy_eq, hg2, drop_take_mid Lp (mu ++ w.take (m - 1)) _ Lp.length m (Nat.le_refl _)
        (by rw [hml])]
      rw [Nat.sub_self, List.drop_zero, List.take_of_length_le (by rw [hml])]
    rw [hsl, delta_append]
    have hsub1 : IsSubword (w.take (m - 1)) (tauIter t [false]) :=
      (isSubword_take (m - 1) hwm1 (isSubword_refl w)).trans hw_sub
    have hdR : (6 : Int) ≤ delta (w.take (m - 1)) :=
      tauIter_factor_delta_ge_six (by omega) hsub1 (by rw [List.length_take_of_le hwm1]; omega)
    have hdmu_gen : (-1 : Int) ≤ delta mu ∧ delta mu ≤ 1 := by
      dsimp [mu]; unfold buildGMid; dsimp only
      split
      · exact ⟨by decide, by decide⟩
      · split
        · exact ⟨by decide, by decide⟩
        · cases ((W.drop s).take (n / 2)).headD false <;> exact ⟨by decide, by decide⟩
    refine ⟨by omega, fun hno hko => ?_⟩
    have hmu_eq : mu = [w.headD false] := by
      dsimp [mu, w]; unfold buildGMid buildGRPure; simp [hno, hko]
    rw [hmu_eq]
    cases hhd : w.headD false
    · have hd : delta [false] = 1 := rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hd]; omega
    · have hd : delta [true] = -1 := rfl
      simp only [↓reduceIte, hd]; omega
  · rintro ⟨hlo, hhi⟩
    have hg2 : buildG W n s ++ buildG W n s = (Lp ++ mu) ++ w ++ buildG W n s := by
      conv_lhs => lhs; rw [hg_parts]
    rw [hg2, drop_take_mid (Lp ++ mu) w (buildG W n s) y m
      (by rw [List.length_append]; omega)
      (by rw [List.length_append]; omega)]
    simp only [List.length_append]
    have hsub1 : IsSubword ((w.drop (y - (Lp.length + mu.length))).take m) (tauIter t [false]) :=
      (isSubword_drop_take w (y - (Lp.length + mu.length)) m (by omega)).trans hw_sub
    have hlen_m : ((w.drop (y - (Lp.length + mu.length))).take m).length = m :=
      List.length_take_of_le (by rw [List.length_drop]; omega)
    exact tauIter_factor_delta_ge_six (by omega) hsub1 (by rw [hlen_m]; omega)

/-! ## Strict Alternation, Three-Block Complementary Identity, and Regime 3 (`M ≥ 29`) -/

theorem buildG_mode_len_identities (W : List Bool) (n s : Nat) (hn : 280 ≤ n)
    (hW : s + n / 2 ≤ W.length) :
    (buildGRPure W n s).length = n / 2 ∧
    (buildGLPure W n s).length + (buildGMid W n s).length + n / 2 = n ∧
    (buildGMid W n s).length ≤ 1 ∧
    n / 2 - 1 ≤ (buildGLPure W n s).length ∧ (buildGLPure W n s).length ≤ n / 2 ∧
    (∀ m : Nat, 2 * m < n →
      m ≤ (buildGLPure W n s).length ∧ m ≤ n / 2 ∧
      2 * m + 1 ≤ 2 * (buildGLPure W n s).length + (buildGMid W n s).length) := by
  have hw_len : ((W.drop s).take (n / 2)).length = n / 2 := by simp; omega
  unfold buildGLPure buildGMid buildGRPure
  dsimp only
  by_cases h1 : (n % 2 == 1) = true
  · have hn_odd : n % 2 = 1 := beq_iff_eq.mp h1
    simp only [h1, ↓reduceIte, length_revComp, List.length_singleton, hw_len]
    exact ⟨trivial, by omega, by omega, by omega, by omega, fun m hm => by omega⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have hn_ev : n % 2 = 0 := by
      have : n % 2 ≠ 1 := fun he => h1 (beq_iff_eq.mpr he)
      omega
    by_cases h2 : ((n / 2) % 2 == 1) = true
    · simp only [h2, ↓reduceIte, length_revComp, List.length_nil, hw_len]
      exact ⟨trivial, by omega, by omega, by omega, by omega, fun m hm => by omega⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, List.length_take, length_revComp,
        List.length_singleton, hw_len]
      exact ⟨trivial, by omega, by omega, by omega, by omega, fun m hm => by omega⟩

theorem large_period_alternation_and_bounds {t n s m st : Nat}
    (ht : 6 ≤ t) (hn : 280 ≤ n)
    {W : List Bool} (hW_eq : W = tauIter t [false])
    (hW : s + n / 2 ≤ W.length)
    (hm_lo : (n / 2) / 2 < m) (hm_2n : 2 * m < n) (hst : st < n)
    (hall : ∀ j : Nat, j < 6 →
      ((((buildG W n s ++ buildG W n s) ++ (buildG W n s ++ buildG W n s)).drop
           (st + j * m)).take m).count false =
      ((((buildG W n s ++ buildG W n s) ++ (buildG W n s ++ buildG W n s)).drop
           st).take m).count false) :
    n - 2 * m ≤ 28 ∧
    ∀ j : Nat, j < 6 →
      let yj := (st + j * m) % n
      ((-7 : Int) ≤ delta (((buildG W n s ++ buildG W n s).drop yj).take m) ∧
        delta (((buildG W n s ++ buildG W n s).drop yj).take m) ≤ 7) ∧
      ((yj < (buildGLPure W n s).length ∧
          (buildGLPure W n s).length + (buildGMid W n s).length < yj + m) ∨
       ((buildGLPure W n s).length + (buildGMid W n s).length < yj ∧ n < yj + m)) := by
  have hk : 140 ≤ n / 2 := by omega
  let Lp := buildGLPure W n s
  let mu := buildGMid W n s
  let w := buildGRPure W n s
  let g := buildG W n s
  have hg_len : g.length = n := buildG_length W n s (by omega) hW
  have hg_pos : 0 < g.length := by omega
  have hg_parts : g = Lp ++ mu ++ w := buildG_eq_parts W n s
  rcases buildG_mode_len_identities W n s hn hW with
    ⟨hw_len, hsum, hmu_le, hLp_lo, hLp_hi, hm_props⟩
  rcases hm_props m hm_2n with ⟨hm_le_Lp, hm_le_k, h2m_id⟩
  change w.length = n / 2 at hw_len
  change Lp.length + mu.length + n / 2 = n at hsum
  change mu.length ≤ 1 at hmu_le
  change n / 2 - 1 ≤ Lp.length at hLp_lo
  change Lp.length ≤ n / 2 at hLp_hi
  change m ≤ Lp.length at hm_le_Lp
  change 2 * m + 1 ≤ 2 * Lp.length + mu.length at h2m_id
  have hm65 : 65 ≤ m := by omega
  have h2m_ge : Lp.length + mu.length ≤ 2 * m := by omega
  let y : Nat → Nat := fun j => (st + j * m) % n
  have hy_lt : ∀ j, y j < n := fun j => Nat.mod_lt _ (by omega)
  have hy_step : ∀ j, y (j + 1) = (y j + m) % n := by
    intro j
    dsimp [y]
    have hc : st + (j + 1) * m = (st + j * m) + m := by rw [Nat.succ_mul, Nat.add_assoc]
    rw [hc, Nat.add_mod, Nat.mod_eq_of_lt (by omega : m < n)]
  have hblk : ∀ j : Nat, j < 6 →
      ((((g ++ g) ++ (g ++ g)).drop (st + j * m)).take m) = ((g ++ g).drop (y j)).take m := by
    intro j hj
    have hbound : (st + j * m) + m ≤ 4 * g.length := by
      rw [hg_len]
      have h1 : (j + 1) * m ≤ 6 * (n / 2) := Nat.mul_le_mul (by omega) hm_le_k
      rw [Nat.succ_mul] at h1; omega
    have hmod := g4_slice_eq_g2_mod g hg_pos (st + j * m) m (by omega) hbound
    simpa [y, hg_len] using hmod
  have hdelta_eq : ∀ i j : Nat, i < 6 → j < 6 →
      delta (((g ++ g).drop (y i)).take m) = delta (((g ++ g).drop (y j)).take m) := by
    intro i j hi hj
    unfold delta
    have hci := hall i hi
    have hcj := hall j hj
    change ((((g ++ g) ++ (g ++ g)).drop (st + i * m)).take m).count false =
      ((((g ++ g) ++ (g ++ g)).drop st).take m).count false at hci
    change ((((g ++ g) ++ (g ++ g)).drop (st + j * m)).take m).count false =
      ((((g ++ g) ++ (g ++ g)).drop st).take m).count false at hcj
    have hb0 := hblk 0 (by decide)
    simp only [Nat.zero_mul, Nat.add_zero] at hb0
    rw [hblk i hi, hb0] at hci
    rw [hblk j hj, hb0] at hcj
    have hli : (((g ++ g).drop (y i)).take m).length = m := by
      have := hy_lt i; simp [hg_len]; omega
    have hlj : (((g ++ g).drop (y j)).take m).length = m := by
      have := hy_lt j; simp [hg_len]; omega
    omega
  let dw0 : Int := if w.headD false then -1 else 1
  have hdw0_cases : dw0 = 1 ∨ dw0 = -1 := by
    dsimp [dw0]; cases w.headD false <;> omega
  -- Helper 1: Type L vs S1 with aL + 1 ≤ bR
  have hTypeL_vs_S1 : ∀ yL y1 : Nat,
      yL + m ≤ Lp.length + mu.length →
      y1 < Lp.length → Lp.length + mu.length < y1 + m → y1 + m ≤ n →
      Lp.length - y1 + 1 ≤ y1 + m - (Lp.length + mu.length) →
      delta (((g ++ g).drop yL).take m) ≠ delta (((g ++ g).drop y1).take m) := by
    intro yL y1 hyL hy1 h1a h1b hdiff heq
    have hnc := buildG_noncrossing_bounds ht hn hW_eq hW yL m hm65
    have hs1 := (buildG_seam1_block_bounds ht hn hW_eq hW y1 m hy1 h1a h1b).2
    dsimp only at hnc hs1
    by_cases hL1 : yL + m ≤ Lp.length
    · have hdL : delta (((g ++ g).drop yL).take m) ≤ -6 := hnc.1 hL1
      by_cases ho : (n % 2 == 1) = true
      · simp only [ho, ↓reduceIte] at hs1
        have hs1v : (-2 : Int) ≤ delta (((g ++ g).drop y1).take m) := hs1.1 (by dsimp [Lp, mu] at *; omega)
        omega
      · simp only [ho, Bool.false_eq_true, ↓reduceIte] at hs1
        by_cases hko : ((n / 2) % 2 == 1) = true
        · simp only [hko, ↓reduceIte] at hs1
          have hs1v : (-3 : Int) ≤ delta (((g ++ g).drop y1).take m) := hs1.1 (by dsimp [Lp, mu] at *; omega)
          omega
        · simp only [hko, Bool.false_eq_true, ↓reduceIte] at hs1
          have hs1v : 2 * dw0 - 3 ≤ delta (((g ++ g).drop y1).take m) := hs1.1 (by dsimp [Lp, mu] at *; omega)
          rcases hdw0_cases with hdw | hdw <;> omega
    · have hdL := hnc.2.1 ⟨by dsimp [Lp] at *; omega, by dsimp [Lp, mu] at *; omega⟩
      have hdL1 : delta (((g ++ g).drop yL).take m) ≤ -5 := hdL.1
      by_cases ho : (n % 2 == 1) = true
      · simp only [ho, ↓reduceIte] at hs1
        have hs1v : (-2 : Int) ≤ delta (((g ++ g).drop y1).take m) := hs1.1 (by dsimp [Lp, mu] at *; omega)
        omega
      · simp only [ho, Bool.false_eq_true, ↓reduceIte] at hs1
        by_cases hko : ((n / 2) % 2 == 1) = true
        · have hmu0 : mu.length = 0 := by dsimp [mu]; unfold buildGMid; simp [ho, hko]
          omega
        · simp only [hko, Bool.false_eq_true, ↓reduceIte] at hs1
          have hdL_ee : delta (((g ++ g).drop yL).take m) ≤ -6 + dw0 :=
            hdL.2 (Bool.eq_false_iff.mpr ho) (Bool.eq_false_iff.mpr hko)
          have hs1v : 2 * dw0 - 3 ≤ delta (((g ++ g).drop y1).take m) := hs1.1 (by dsimp [Lp, mu] at *; omega)
          rcases hdw0_cases with hdw | hdw <;> omega
  -- Helper 2: Type R vs S1 with bR + 1 ≤ aL
  have hTypeR_vs_S1 : ∀ yR y1 : Nat,
      Lp.length ≤ yR → yR + m ≤ n →
      y1 < Lp.length → Lp.length + mu.length < y1 + m → y1 + m ≤ n →
      y1 + m - (Lp.length + mu.length) + 1 ≤ Lp.length - y1 →
      delta (((g ++ g).drop yR).take m) ≠ delta (((g ++ g).drop y1).take m) := by
    intro yR y1 hyR1 hyR2 hy1 h1a h1b hdiff heq
    have hnc := buildG_noncrossing_bounds ht hn hW_eq hW yR m hm65
    have hs1 := (buildG_seam1_block_bounds ht hn hW_eq hW y1 m hy1 h1a h1b).2
    dsimp only at hnc hs1
    by_cases hR2 : Lp.length + mu.length ≤ yR
    · have hdR : (6 : Int) ≤ delta (((g ++ g).drop yR).take m) := hnc.2.2.2 ⟨hR2, hyR2⟩
      by_cases ho : (n % 2 == 1) = true
      · simp only [ho, ↓reduceIte] at hs1
        have hs1v : delta (((g ++ g).drop y1).take m) ≤ 4 := hs1.2 (by dsimp [Lp, mu] at *; omega)
        omega
      · simp only [ho, Bool.false_eq_true, ↓reduceIte] at hs1
        by_cases hko : ((n / 2) % 2 == 1) = true
        · simp only [hko, ↓reduceIte] at hs1
          have hs1v : delta (((g ++ g).drop y1).take m) ≤ 3 := hs1.2 (by dsimp [Lp, mu] at *; omega)
          omega
        · simp only [hko, Bool.false_eq_true, ↓reduceIte] at hs1
          have hs1v : delta (((g ++ g).drop y1).take m) ≤ 2 * dw0 + 3 := hs1.2 (by dsimp [Lp, mu] at *; omega)
          rcases hdw0_cases with hdw | hdw <;> omega
    · have hdR := hnc.2.2.1 ⟨by dsimp [Lp] at *; omega, hyR2, by dsimp [Lp, mu] at *; omega⟩
      have hdR1 : (5 : Int) ≤ delta (((g ++ g).drop yR).take m) := hdR.1
      by_cases ho : (n % 2 == 1) = true
      · simp only [ho, ↓reduceIte] at hs1
        have hs1v : delta (((g ++ g).drop y1).take m) ≤ 4 := hs1.2 (by dsimp [Lp, mu] at *; omega)
        omega
      · simp only [ho, Bool.false_eq_true, ↓reduceIte] at hs1
        by_cases hko : ((n / 2) % 2 == 1) = true
        · have hmu0 : mu.length = 0 := by dsimp [mu]; unfold buildGMid; simp [ho, hko]
          omega
        · simp only [hko, Bool.false_eq_true, ↓reduceIte] at hs1
          have hdR_ee : 6 + dw0 ≤ delta (((g ++ g).drop yR).take m) :=
            hdR.2 (Bool.eq_false_iff.mpr ho) (Bool.eq_false_iff.mpr hko)
          have hs1v : delta (((g ++ g).drop y1).take m) ≤ 2 * dw0 + 3 := hs1.2 (by dsimp [Lp, mu] at *; omega)
          rcases hdw0_cases with hdw | hdw <;> omega
  have hTypeL_le : ∀ yL : Nat, yL + m ≤ Lp.length + mu.length →
      delta (((g ++ g).drop yL).take m) ≤ -5 := by
    intro yL hyL
    have hnc := buildG_noncrossing_bounds ht hn hW_eq hW yL m hm65
    dsimp only at hnc
    by_cases h1 : yL + m ≤ Lp.length
    · have hv : delta (((g ++ g).drop yL).take m) ≤ -6 := hnc.1 h1
      omega
    · have hv : delta (((g ++ g).drop yL).take m) ≤ -5 :=
        (hnc.2.1 ⟨by dsimp [Lp, mu] at *; omega, by dsimp [Lp, mu] at *; omega⟩).1
      omega
  have hTypeR_ge : ∀ yR : Nat, Lp.length ≤ yR → yR + m ≤ n →
      5 ≤ delta (((g ++ g).drop yR).take m) := by
    intro yR hyR1 hyR2
    have hnc := buildG_noncrossing_bounds ht hn hW_eq hW yR m hm65
    dsimp only at hnc
    by_cases h1 : Lp.length + mu.length ≤ yR
    · have hv : (6 : Int) ≤ delta (((g ++ g).drop yR).take m) := hnc.2.2.2 ⟨h1, hyR2⟩
      omega
    · have hv : (5 : Int) ≤ delta (((g ++ g).drop yR).take m) :=
        (hnc.2.2.1 ⟨by dsimp [Lp, mu] at *; omega, hyR2, by dsimp [Lp, mu] at *; omega⟩).1
      omega
  have hS2_bounds : ∀ ys : Nat,
      Lp.length + mu.length < ys → ys < n → n < ys + m → ys + m ≤ n + Lp.length →
      (ys + m - n ≤ n - ys → (-3 : Int) ≤ delta (((g ++ g).drop ys).take m)) ∧
      (n - ys < ys + m - n → delta (((g ++ g).drop ys).take m) ≤ 3) := by
    intro ys h1 h2 h3 h4
    exact (buildG_seam2_block_bounds ht hn hW_eq hW ys m h1 h2 h3 h4).2
  -- Prove every block j < 6 is either Strict S1 or Strict S2
  have hCross : ∀ j : Nat, j < 6 →
      (y j < Lp.length ∧ Lp.length + mu.length < y j + m) ∨
      (Lp.length + mu.length < y j ∧ n < y j + m) := by
    intro j hj
    have hyj := hy_lt j
    by_cases hS1 : y j < Lp.length ∧ Lp.length + mu.length < y j + m
    · exact Or.inl hS1
    · by_cases hS2 : Lp.length + mu.length < y j ∧ n < y j + m
      · exact Or.inr hS2
      · exfalso
        have hLR : (y j + m ≤ Lp.length + mu.length) ∨ (Lp.length ≤ y j ∧ y j + m ≤ n) := by
          omega
        rcases hLR with hL | ⟨hR1, hR2⟩
        · -- Type L at j
          have hd_j := hTypeL_le (y j) hL
          by_cases hj3 : j ≤ 3
          · have hy1_eq : y (j + 1) = y j + m := by
              rw [hy_step j, Nat.mod_eq_of_lt (by omega)]
            by_cases h1R : Lp.length ≤ y (j + 1)
            · have hd_1 := hTypeR_ge (y (j + 1)) h1R (by omega)
              have := hdelta_eq j (j + 1) hj (by omega); omega
            · have hy2_eq : y (j + 2) = y j + 2 * m := by
                have hs1 := hy_step (j + 1)
                have hc : j + 1 + 1 = j + 2 := rfl
                rw [hc, hy1_eq, Nat.mod_eq_of_lt (by omega)] at hs1
                omega
              by_cases h2n : y (j + 2) + m ≤ n
              · have hd_2 := hTypeR_ge (y (j + 2)) (by omega) h2n
                have := hdelta_eq j (j + 2) hj (by omega); omega
              · have hs2 := hS2_bounds (y (j + 2)) (by omega) (by omega) (by omega) (by omega)
                by_cases hba : y (j + 2) + m - n ≤ n - y (j + 2)
                · have hd_2 := hs2.1 hba
                  have := hdelta_eq j (j + 2) hj (by omega); omega
                · exact hTypeL_vs_S1 (y j) (y (j + 1)) hL (by omega) (by omega) (by omega)
                    (by omega) (hdelta_eq j (j + 1) hj (by omega))
          · have hyjm1 := hy_lt (j - 1)
            have hyjm2 := hy_lt (j - 2)
            have hs_m1 : (y (j - 1) + m) % n = y j := by
              have h := hy_step (j - 1); have hc : j - 1 + 1 = j := by omega
              rw [hc] at h; exact h.symm
            have hs_m2 : (y (j - 2) + m) % n = y (j - 1) := by
              have h := hy_step (j - 2); have hc : j - 2 + 1 = j - 1 := by omega
              rw [hc] at h; exact h.symm
            rw [add_mod_step hyjm1 (by omega)] at hs_m1
            rw [add_mod_step hyjm2 (by omega)] at hs_m2
            by_cases hm1_lt : y (j - 1) + m < n
            · simp only [hm1_lt, ↓reduceIte] at hs_m1
              have hym1_0 : y (j - 1) = 0 := by omega
              have hym2_eq : y (j - 2) = n - m := by split at hs_m2 <;> omega
              have hd_m2 := hTypeR_ge (y (j - 2)) (by omega) (by omega)
              have := hdelta_eq j (j - 2) hj (by omega); omega
            · simp only [hm1_lt, ↓reduceIte] at hs_m1
              by_cases hm1_eq_n : y (j - 1) + m = n
              · have hd_m1 := hTypeR_ge (y (j - 1)) (by omega) (by omega)
                have := hdelta_eq j (j - 1) hj (by omega); omega
              · have hym1_eq : y (j - 1) = n + y j - m := by omega
                have hs2 := hS2_bounds (y (j - 1)) (by omega) (by omega) (by omega) (by omega)
                by_cases hba : y (j - 1) + m - n ≤ n - y (j - 1)
                · have hd_m1 := hs2.1 hba
                  have := hdelta_eq j (j - 1) hj (by omega); omega
                · have hym2_eq : y (j - 2) = n + y j - 2 * m := by split at hs_m2 <;> omega
                  by_cases hm2_R : Lp.length ≤ y (j - 2)
                  · have hd_m2 := hTypeR_ge (y (j - 2)) hm2_R (by omega)
                    have := hdelta_eq j (j - 2) hj (by omega); omega
                  · exact hTypeL_vs_S1 (y j) (y (j - 2)) hL (by omega) (by omega) (by omega)
                      (by omega) (hdelta_eq j (j - 2) hj (by omega))
        · -- Type R at j
          have hd_j := hTypeR_ge (y j) hR1 hR2
          by_cases hj3 : j ≤ 3
          · by_cases hjn : y j + m = n
            · have hy1_0 : y (j + 1) = 0 := by rw [hy_step j, hjn, Nat.mod_self]
              have hd_1 := hTypeL_le (y (j + 1)) (by omega)
              have := hdelta_eq j (j + 1) hj (by omega); omega
            · have hy1_eq : y (j + 1) = y j + m := by
                rw [hy_step j, Nat.mod_eq_of_lt (by omega)]
              by_cases h1n : y (j + 1) + m = n
              · have hy2_0 : y (j + 2) = 0 := by
                  have hs1 := hy_step (j + 1); have hc : j + 1 + 1 = j + 2 := rfl
                  rw [hc, h1n, Nat.mod_self] at hs1; exact hs1
                have hd_2 := hTypeL_le (y (j + 2)) (by omega)
                have := hdelta_eq j (j + 2) hj (by omega); omega
              · have hy1_gt_n : n < y (j + 1) + m := by omega
                have hs2 := hS2_bounds (y (j + 1)) (by omega) (by omega) hy1_gt_n (by omega)
                by_cases hab : n - y (j + 1) < y (j + 1) + m - n
                · have hd_1 := hs2.2 hab
                  have := hdelta_eq j (j + 1) hj (by omega); omega
                · have hy1_lt := hy_lt (j + 1)
                  have hy2_eq : y (j + 2) = y j + 2 * m - n := by
                    have hs1 := hy_step (j + 1); have hc : j + 1 + 1 = j + 2 := rfl
                    rw [hc, add_mod_step hy1_lt (by omega)] at hs1
                    split at hs1 <;> omega
                  by_cases h2L : y (j + 2) + m ≤ Lp.length + mu.length
                  · have hd_2 := hTypeL_le (y (j + 2)) h2L
                    have := hdelta_eq j (j + 2) hj (by omega); omega
                  · exact hTypeR_vs_S1 (y j) (y (j + 2)) hR1 hR2 (by omega) (by omega) (by omega)
                      (by omega) (hdelta_eq j (j + 2) hj (by omega))
          · have hyjm1 := hy_lt (j - 1)
            have hyjm2 := hy_lt (j - 2)
            have hs_m1 : (y (j - 1) + m) % n = y j := by
              have h := hy_step (j - 1); have hc : j - 1 + 1 = j := by omega
              rw [hc] at h; exact h.symm
            have hs_m2 : (y (j - 2) + m) % n = y (j - 1) := by
              have h := hy_step (j - 2); have hc : j - 2 + 1 = j - 1 := by omega
              rw [hc] at h; exact h.symm
            rw [add_mod_step hyjm1 (by omega)] at hs_m1
            rw [add_mod_step hyjm2 (by omega)] at hs_m2
            have hym1_eq : y (j - 1) = y j - m := by split at hs_m1 <;> omega
            by_cases hm1_L : y j ≤ Lp.length + mu.length
            · have hd_m1 := hTypeL_le (y (j - 1)) (by omega)
              have := hdelta_eq j (j - 1) hj (by omega); omega
            · by_cases hm1_ge_Lp : Lp.length ≤ y (j - 1)
              · have hym2_eq : y (j - 2) = y (j - 1) - m := by split at hs_m2 <;> omega
                have hd_m2 := hTypeL_le (y (j - 2)) (by omega)
                have := hdelta_eq j (j - 2) hj (by omega); omega
              · by_cases hm1_ge_m : m ≤ y (j - 1)
                · have hym2_eq : y (j - 2) = y (j - 1) - m := by split at hs_m2 <;> omega
                  have hd_m2 := hTypeL_le (y (j - 2)) (by omega)
                  have := hdelta_eq j (j - 2) hj (by omega); omega
                · have hym2_eq : y (j - 2) = n + y j - 2 * m := by split at hs_m2 <;> omega
                  have hs2 := hS2_bounds (y (j - 2)) (by omega) (by omega) (by omega) (by omega)
                  by_cases hab : n - y (j - 2) < y (j - 2) + m - n
                  · have hd_m2 := hs2.2 hab
                    have := hdelta_eq j (j - 2) hj (by omega); omega
                  · exact hTypeR_vs_S1 (y j) (y (j - 1)) hR1 hR2 (by omega) (by omega) (by omega)
                      (by omega) (hdelta_eq j (j - 1) hj (by omega))
  -- Strict alternation: S1 at j forces S2 at j + 1, and S2 at j forces S1 at j + 1
  have hS1_to_S2 : ∀ j : Nat, j < 5 →
      y j < Lp.length ∧ Lp.length + mu.length < y j + m →
      y (j + 1) = y j + m ∧ Lp.length + mu.length < y (j + 1) ∧ n < y (j + 1) + m := by
    intro j hj ⟨h1, h2⟩
    have hy1_eq : y (j + 1) = y j + m := by rw [hy_step j, Nat.mod_eq_of_lt (by omega)]
    rcases hCross (j + 1) (by omega) with ⟨hc1, _⟩ | ⟨hc1, hc2⟩
    · omega
    · exact ⟨hy1_eq, hc1, hc2⟩
  have hS2_to_S1 : ∀ j : Nat, j < 5 →
      Lp.length + mu.length < y j ∧ n < y j + m →
      y (j + 1) = y j + m - n ∧ y (j + 1) < Lp.length ∧ Lp.length + mu.length < y (j + 1) + m := by
    intro j hj ⟨h1, h2⟩
    have hyj_lt := hy_lt j
    have hy1_eq : y (j + 1) = y j + m - n := by
      rw [hy_step j, add_mod_step hyj_lt (by omega)]
      split <;> omega
    rcases hCross (j + 1) (by omega) with ⟨hc1, hc2⟩ | ⟨hc1, _⟩
    · exact ⟨hy1_eq, hc1, hc2⟩
    · omega
  -- Extract an S1 → S2 → S1 triple at idx ∈ {0, 1}
  have hTriple : ∃ idx : Nat, idx ≤ 1 ∧
      y idx < Lp.length ∧ Lp.length + mu.length < y idx + m ∧
      y (idx + 1) = y idx + m ∧ y (idx + 1) < n ∧ n < y idx + 2 * m ∧
      y (idx + 2) = y idx + 2 * m - n ∧
      y (idx + 2) < Lp.length ∧ Lp.length + mu.length < y (idx + 2) + m := by
    rcases hCross 0 (by decide) with h0 | h0
    · rcases hS1_to_S2 0 (by decide) h0 with ⟨he1, hs2a, hs2b⟩
      have h01 : 0 + 1 = 1 := rfl
      have h02 : 0 + 2 = 2 := rfl
      have h11 : 1 + 1 = 2 := rfl
      rw [h01] at he1 hs2a hs2b
      rcases hS2_to_S1 1 (by decide) ⟨hs2a, hs2b⟩ with ⟨he2, hs1a, hs1b⟩
      rw [h11] at he2 hs1a hs1b
      exact ⟨0, by decide, h0.1, h0.2, by rw [h01]; exact he1, by rw [h01]; exact hy_lt 1,
        by omega, by rw [h02]; omega, by rwa [h02], by rwa [h02]⟩
    · rcases hS2_to_S1 0 (by decide) h0 with ⟨_, hs1a, hs1b⟩
      have h01 : 0 + 1 = 1 := rfl
      have h11 : 1 + 1 = 2 := rfl
      have h12 : 1 + 2 = 3 := rfl
      have h21 : 2 + 1 = 3 := rfl
      rw [h01] at hs1a hs1b
      rcases hS1_to_S2 1 (by decide) ⟨hs1a, hs1b⟩ with ⟨he1, hs2a, hs2b⟩
      rw [h11] at he1 hs2a hs2b
      rcases hS2_to_S1 2 (by decide) ⟨hs2a, hs2b⟩ with ⟨he2, hs1a', hs1b'⟩
      rw [h21] at he2 hs1a' hs1b'
      exact ⟨1, by decide, hs1a, hs1b, by rw [h11]; exact he1, by rw [h11]; exact hy_lt 2,
        by omega, by rw [h12]; omega, by rwa [h12], by rwa [h12]⟩
  rcases hTriple with
    ⟨idx, hidx_le, hy0_Lp, hy0_hi, hy1_eq, hy1_lt_n, hy0_2m, hy2_eq, hy2_Lp, hy2_hi⟩
  let M := n - 2 * m
  have hM_pos : 1 ≤ M := by dsimp [M]; omega
  have hy0_gt_M : M < y idx := by dsimp [M]; omega
  -- Identity 1: full rotation starting at y idx - M equals s0 ++ v0 ++ v1
  have hRot1 : delta g =
      delta ((Lp.drop (y idx - M)).take M) +
      delta (((g ++ g).drop (y idx)).take m) +
      delta (((g ++ g).drop (y (idx + 1))).take m) := by
    have hcd := (cyclic_slice_delta g (y idx - M) (by omega)).symm
    rw [hg_len] at hcd
    have h1 : ((g ++ g).drop (y idx - M)).take (M + (m + m)) =
        ((g ++ g).drop (y idx - M)).take M ++ ((g ++ g).drop (y idx)).take (m + m) := by
      conv_lhs =>
        rw [← List.take_append_drop M ((g ++ g).drop (y idx - M)), List.take_append]
      have htM : (((g ++ g).drop (y idx - M)).take M).length = M := by
        simp [hg_len]; dsimp [M]; omega
      rw [htM, List.take_of_length_le (by rw [htM]; omega), List.drop_drop]
      have ha : (y idx - M) + M = y idx := by omega
      have hb : M + (m + m) - M = m + m := by omega
      rw [ha, hb]
    have h2 : ((g ++ g).drop (y idx)).take (m + m) =
        ((g ++ g).drop (y idx)).take m ++ ((g ++ g).drop (y idx + m)).take m := by
      conv_lhs =>
        rw [← List.take_append_drop m ((g ++ g).drop (y idx)), List.take_append]
      have htm : (((g ++ g).drop (y idx)).take m).length = m := by simp [hg_len]; omega
      rw [htm, List.take_of_length_le (by rw [htm]; omega), List.drop_drop]
      have hb : m + m - m = m := by omega
      rw [hb]
    have hs0_eq : (((g ++ g).drop (y idx - M)).take M) = (Lp.drop (y idx - M)).take M := by
      have hg2 : g ++ g = ([] : List Bool) ++ Lp ++ (mu ++ w ++ g) := by
        conv_lhs => lhs; rw [hg_parts]
        simp [List.append_assoc]
      rw [hg2, drop_take_mid [] Lp _ (y idx - M) M (by simp) (by simp; omega)]
      simp
    have hn_eq : n = M + (m + m) := by dsimp [M]; omega
    rw [hcd, hn_eq, h1, h2, hs0_eq, ← hy1_eq, delta_append, delta_append]
    omega
  -- Identity 2: full rotation starting at y (idx + 1) equals v1 ++ v2 ++ t0
  have hRot2 : delta g =
      delta (((g ++ g).drop (y (idx + 1))).take m) +
      delta (((g ++ g).drop (y (idx + 2))).take m) +
      delta ((w.drop ((y (idx + 2) + m) - (Lp.length + mu.length))).take M) := by
    have hcd := (cyclic_slice_delta g (y (idx + 1)) (by omega)).symm
    rw [hg_len] at hcd
    have h1 : ((g ++ g).drop (y (idx + 1))).take (m + (m + M)) =
        ((g ++ g).drop (y (idx + 1))).take m ++
        ((g ++ g).drop (y (idx + 1) + m)).take (m + M) := by
      conv_lhs =>
        rw [← List.take_append_drop m ((g ++ g).drop (y (idx + 1))), List.take_append]
      have htm : (((g ++ g).drop (y (idx + 1))).take m).length = m := by simp [hg_len]; omega
      rw [htm, List.take_of_length_le (by rw [htm]; omega), List.drop_drop]
      have hb : m + (m + M) - m = m + M := by omega
      rw [hb]
    have hshift_n : ((g ++ g).drop (y (idx + 1) + m)).take (m + M) =
        ((g ++ g).drop (y (idx + 2))).take (m + M) := by
      have hidx_n : y (idx + 1) + m = g.length + y (idx + 2) := by rw [hg_len]; omega
      rw [hidx_n]
      have hgg : g ++ g = g ++ g ++ [] := by simp
      conv_lhs => rw [hgg]
      rw [drop_take_mid g g [] (g.length + y (idx + 2)) (m + M) (by omega)
        (by rw [hg_len]; dsimp [M]; omega)]
      have hsub : g.length + y (idx + 2) - g.length = y (idx + 2) := by omega
      rw [hsub]
      have hm2 := drop_take_mid ([] : List Bool) g g (y (idx + 2)) (m + M) (by simp)
        (by simp [hg_len]; dsimp [M]; omega)
      simp only [List.nil_append, List.length_nil, Nat.sub_zero] at hm2
      exact hm2.symm
    have h2 : ((g ++ g).drop (y (idx + 2))).take (m + M) =
        ((g ++ g).drop (y (idx + 2))).take m ++
        ((g ++ g).drop (y (idx + 2) + m)).take M := by
      conv_lhs =>
        rw [← List.take_append_drop m ((g ++ g).drop (y (idx + 2))), List.take_append]
      have htm : (((g ++ g).drop (y (idx + 2))).take m).length = m := by simp [hg_len]; omega
      rw [htm, List.take_of_length_le (by rw [htm]; omega), List.drop_drop]
      have hb : m + M - m = M := by omega
      rw [hb]
    have ht0_eq : (((g ++ g).drop (y (idx + 2) + m)).take M) =
        (w.drop ((y (idx + 2) + m) - (Lp.length + mu.length))).take M := by
      have hg2 : g ++ g = (Lp ++ mu) ++ w ++ g := by
        conv_lhs => lhs; rw [hg_parts]
      rw [hg2, drop_take_mid (Lp ++ mu) w g (y (idx + 2) + m) M (by simp; omega)
        (by simp [hw_len]; dsimp [M]; omega)]
      simp
    have hn_eq : n = m + (m + M) := by dsimp [M]; omega
    rw [hcd, hn_eq, h1, hshift_n, h2, ht0_eq, delta_append, delta_append]
    omega
  have hw_sub : IsSubword w (tauIter t [false]) := by
    rw [← hW_eq]; exact isSubword_drop_take W s (n / 2) hW
  have hLp_sub : IsSubword Lp (revComp w) := by
    dsimp [Lp]; unfold buildGLPure; dsimp only
    split
    · exact isSubword_refl _
    · split
      · exact isSubword_refl _
      · exact isSubword_take (n / 2 - 1) (by simp; omega) (isSubword_refl _)
  let s0 := (Lp.drop (y idx - M)).take M
  let t0 := (w.drop ((y (idx + 2) + m) - (Lp.length + mu.length))).take M
  have hs0_sub : IsSubword s0 (revComp w) :=
    (isSubword_drop_take Lp (y idx - M) M (by omega)).trans hLp_sub
  have ht0_sub : IsSubword t0 (tauIter t [false]) :=
    (isSubword_drop_take w ((y (idx + 2) + m) - (Lp.length + mu.length)) M
      (by rw [hw_len]; dsimp [M]; omega)).trans hw_sub
  have hs0_len : s0.length = M := by simp [s0]; omega
  have ht0_len : t0.length = M := by simp [t0]; rw [hw_len]; dsimp [M]; omega
  have hd_v0_v2 : delta (((g ++ g).drop (y idx)).take m) =
      delta (((g ++ g).drop (y (idx + 2))).take m) :=
    hdelta_eq idx (idx + 2) (by omega) (by omega)
  have hds0_eq_dt0 : delta s0 = delta t0 := by dsimp [s0, t0]; omega
  have hM_le_28 : M ≤ 28 := by
    by_contra hgt
    have hd_s0 : delta s0 ≤ -1 :=
      revComp_factor_delta_le_neg_one (by omega) hw_sub hs0_sub (by rw [hs0_len]; omega)
    have hd_t0 : 1 ≤ delta t0 :=
      tauIter_factor_delta_ge_one (by omega) ht0_sub (by rw [ht0_len]; omega)
    omega
  have hdt0_12 : (-12 : Int) ≤ delta t0 ∧ delta t0 ≤ 12 :=
    tauIter_factor_abs_delta_le_twelve (by omega) ht0_sub (by rw [ht0_len]; omega)
  have hdg_2 := buildG_delta_abs_le_two W n s hn hW
  have hd_v1_v2 : delta (((g ++ g).drop (y (idx + 1))).take m) =
      delta (((g ++ g).drop (y (idx + 2))).take m) :=
    hdelta_eq (idx + 1) (idx + 2) (by omega) (by omega)
  refine ⟨hM_le_28, fun j hj => ⟨?_, hCross j hj⟩⟩
  have hdj : delta (((g ++ g).drop (y j)).take m) =
      delta (((g ++ g).drop (y (idx + 1))).take m) :=
    hdelta_eq j (idx + 1) hj (by omega)
  change -2 ≤ delta g ∧ delta g ≤ 2 at hdg_2
  dsimp [t0] at hdt0_12
  change (-7 : Int) ≤ delta (((g ++ g).drop (y j)).take m) ∧
    delta (((g ++ g).drop (y j)).take m) ≤ 7
  omega

/-! ## Master Four-Piece Deletion Lemma and Regime 4 (`1 ≤ M ≤ 28`) -/

theorem fourPiece_deletion_sound (A B u nu : List Bool) (d : Nat)
    (hA : A.length = d) (hB : B.length = d) (hu_pos : 0 < u.length)
    (m st : Nat) (hm_gt : 2 * d < m)
    (hM_lo : 1 ≤ (revComp B ++ revComp u ++ revComp A ++ nu ++ A ++ u ++ B).length - 2 * m)
    (hM_hi : (revComp B ++ revComp u ++ revComp A ++ nu ++ A ++ u ++ B).length - 2 * m ≤ 28)
    (hst : st < (revComp B ++ revComp u ++ revComp A ++ nu ++ A ++ u ++ B).length)
    (hSynOk : AvoidsCyclicAbelianSixInRange
      (((revComp u ++ nu ++ u).length - 27) / 2)
      (((revComp u ++ nu ++ u).length - 1) / 2)
      (revComp u ++ nu ++ u))
    (hcuts : ∀ j : Nat, j < 6 →
      let g := revComp B ++ revComp u ++ revComp A ++ nu ++ A ++ u ++ B
      let yj := (st + j * m) % g.length
      (d ≤ yj ∧ yj < d + u.length ∧
        3 * d + u.length + nu.length ≤ yj + m ∧ yj + m < 3 * d + 2 * u.length + nu.length) ∨
      (3 * d + u.length + nu.length ≤ yj ∧ yj < 3 * d + 2 * u.length + nu.length ∧
        g.length + d ≤ yj + m ∧ yj + m < g.length + d + u.length)) :
    ¬ ∀ j : Nat, j < 6 →
      let g := revComp B ++ revComp u ++ revComp A ++ nu ++ A ++ u ++ B
      let g4 := (g ++ g) ++ (g ++ g)
      ((g4.drop (st + j * m)).take m).count false = ((g4.drop st).take m).count false := by
  intro hall
  let g := revComp B ++ revComp u ++ revComp A ++ nu ++ A ++ u ++ B
  let gSyn := revComp u ++ nu ++ u
  have hn_eq : g.length = 4 * d + 2 * u.length + nu.length := by
    dsimp [g]; simp [hA, hB]; omega
  have hnSyn_eq : gSyn.length = 2 * u.length + nu.length := by
    dsimp [gSyn]; simp; omega
  have hg_pos : 0 < g.length := by omega
  have hgSyn_pos : 0 < gSyn.length := by omega
  let mSyn := m - 2 * d
  have hmSyn_range : (gSyn.length - 27) / 2 ≤ mSyn ∧ mSyn ≤ (gSyn.length - 1) / 2 := by
    dsimp [mSyn]; change 1 ≤ g.length - 2 * m at hM_lo
    change g.length - 2 * m ≤ 28 at hM_hi; omega
  let y : Nat → Nat := fun j => (st + j * m) % g.length
  have hy_lt : ∀ j, y j < g.length := fun j => Nat.mod_lt _ hg_pos
  have hy_step : ∀ j, y (j + 1) = (y j + m) % g.length := by
    intro j
    dsimp [y]
    have hc : st + (j + 1) * m = (st + j * m) + m := by rw [Nat.succ_mul, Nat.add_assoc]
    change 1 ≤ g.length - 2 * m at hM_lo
    rw [hc, Nat.add_mod, Nat.mod_eq_of_lt (by omega : m < g.length)]
  let pi : Nat → Nat := fun yv => if yv < d + u.length then yv - d else yv - 3 * d
  have hpi0_lt : pi (y 0) < gSyn.length := by
    have hc0 := hcuts 0 (by decide)
    change (d ≤ y 0 ∧ y 0 < d + u.length ∧ _) ∨ (3 * d + u.length + nu.length ≤ y 0 ∧
      y 0 < 3 * d + 2 * u.length + nu.length ∧ _) at hc0
    dsimp [pi]
    rcases hc0 with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ <;> (split <;> omega)
  have hpi_step : ∀ j : Nat, j < 5 → pi (y (j + 1)) = (pi (y j) + mSyn) % gSyn.length := by
    intro j hj
    have hcj := hcuts j (by omega)
    change (d ≤ y j ∧ y j < d + u.length ∧
        3 * d + u.length + nu.length ≤ y j + m ∧ y j + m < 3 * d + 2 * u.length + nu.length) ∨
      (3 * d + u.length + nu.length ≤ y j ∧ y j < 3 * d + 2 * u.length + nu.length ∧
        g.length + d ≤ y j + m ∧ y j + m < g.length + d + u.length) at hcj
    rcases hcj with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · have hy1_eq : y (j + 1) = y j + m := by
        rw [hy_step j, Nat.mod_eq_of_lt (by omega)]
      have hpi_j : pi (y j) = y j - d := by dsimp [pi]; split <;> omega
      have hpi_j1 : pi (y (j + 1)) = y j + m - 3 * d := by
        rw [hy1_eq]; dsimp [pi]; split <;> omega
      rw [hpi_j, hpi_j1, Nat.mod_eq_of_lt (by dsimp [mSyn]; omega)]
      dsimp [mSyn]; omega
    · have hy1_eq : y (j + 1) = y j + m - g.length := by
        have hyj_lt := hy_lt j
        rw [hy_step j, add_mod_step hyj_lt (by change 1 ≤ g.length - 2 * m at hM_lo; omega)]
        split <;> omega
      have hpi_j : pi (y j) = y j - 3 * d := by dsimp [pi]; split <;> omega
      have hpi_j1 : pi (y (j + 1)) = y j + m - g.length - d := by
        rw [hy1_eq]; dsimp [pi]; split <;> omega
      have hpi_lt : pi (y j) < gSyn.length := by rw [hpi_j]; omega
      rw [add_mod_step hpi_lt (by dsimp [mSyn]; omega), hpi_j1, hpi_j]
      dsimp [mSyn]; split <;> omega
  have hpi_iter : ∀ j : Nat, j < 6 → pi (y j) = (pi (y 0) + j * mSyn) % gSyn.length := by
    intro j hj
    induction j with
    | zero => simp [Nat.mod_eq_of_lt hpi0_lt]
    | succ j' ih =>
        rw [hpi_step j' (by omega), ih (by omega)]
        have hc : pi (y 0) + (j' + 1) * mSyn = (pi (y 0) + j' * mSyn) + mSyn := by
          rw [Nat.succ_mul, Nat.add_assoc]
        rw [hc, Nat.mod_add_mod]
  have hcnt_diff : ∀ j : Nat, j < 6 →
      (((g ++ g).drop (y j)).take m).count false =
        (((gSyn ++ gSyn).drop (pi (y j))).take mSyn).count false + d := by
    intro j hj
    have hcj := hcuts j hj
    change (d ≤ y j ∧ y j < d + u.length ∧
        3 * d + u.length + nu.length ≤ y j + m ∧ y j + m < 3 * d + 2 * u.length + nu.length) ∨
      (3 * d + u.length + nu.length ≤ y j ∧ y j < 3 * d + 2 * u.length + nu.length ∧
        g.length + d ≤ y j + m ∧ y j + m < g.length + d + u.length) at hcj
    rcases hcj with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · let alpha := y j - d
      let beta := y j + m - (3 * d + u.length + nu.length)
      have halpha : alpha < u.length := by dsimp [alpha]; omega
      have hbeta : beta < u.length := by dsimp [beta]; omega
      have hpi_j : pi (y j) = alpha := by dsimp [pi, alpha]; split <;> omega
      have hru_sp : revComp u = (revComp u).take alpha ++ (revComp u).drop alpha :=
        (List.take_append_drop alpha (revComp u)).symm
      have hu_sp : u = u.take beta ++ u.drop beta := (List.take_append_drop beta u).symm
      have hgg_slice : (((g ++ g).drop (y j)).take m) =
          ((revComp u).drop alpha) ++ revComp A ++ nu ++ A ++ (u.take beta) := by
        have hsp : g ++ g =
            (revComp B ++ (revComp u).take alpha) ++
            (((revComp u).drop alpha) ++ revComp A ++ nu ++ A ++ (u.take beta)) ++
            ((u.drop beta) ++ B ++ g) := by
          have hfirst : g =
              revComp B ++ ((revComp u).take alpha ++ (revComp u).drop alpha) ++ revComp A ++
                nu ++ A ++ (u.take beta ++ u.drop beta) ++ B := by
            dsimp [g]
            exact congrArg (· ++ B)
              (congrArg₂ (· ++ ·)
                (congrArg (fun x => revComp B ++ x ++ revComp A ++ nu ++ A) hru_sp)
                hu_sp)
          have hc := congrArg₂ (· ++ ·) hfirst (@rfl _ g)
          simpa only [List.append_assoc] using hc
        have htl : (revComp B ++ (revComp u).take alpha).length = y j := by
          rw [List.length_append, length_revComp, hB, List.length_take_of_le (by simp; omega)]
          dsimp [alpha]; omega
        have hml : (((revComp u).drop alpha) ++ revComp A ++ nu ++ A ++ (u.take beta)).length = m := by
          simp only [List.length_append, List.length_drop, length_revComp, hA,
            List.length_take_of_le (by omega : beta ≤ u.length)]
          dsimp [alpha, beta]; omega
        rw [hsp, drop_take_mid (revComp B ++ (revComp u).take alpha)
          (((revComp u).drop alpha) ++ revComp A ++ nu ++ A ++ (u.take beta)) _ (y j) m
          (by rw [htl]) (by rw [htl, hml])]
        rw [htl, Nat.sub_self, List.drop_zero, List.take_of_length_le (by rw [hml])]
      have hgs_slice : (((gSyn ++ gSyn).drop (pi (y j))).take mSyn) =
          ((revComp u).drop alpha) ++ nu ++ (u.take beta) := by
        rw [hpi_j]
        have hsp : gSyn ++ gSyn =
            ((revComp u).take alpha) ++
            (((revComp u).drop alpha) ++ nu ++ (u.take beta)) ++
            ((u.drop beta) ++ gSyn) := by
          have hfirst : gSyn =
              ((revComp u).take alpha ++ (revComp u).drop alpha) ++ nu ++
                (u.take beta ++ u.drop beta) := by
            dsimp [gSyn]
            exact congrArg₂ (· ++ ·) (congrArg (· ++ nu) hru_sp) hu_sp
          have hc := congrArg₂ (· ++ ·) hfirst (@rfl _ gSyn)
          simpa only [List.append_assoc] using hc
        have htl : ((revComp u).take alpha).length = alpha :=
          List.length_take_of_le (by simp; omega)
        have hml : (((revComp u).drop alpha) ++ nu ++ (u.take beta)).length = mSyn := by
          simp only [List.length_append, List.length_drop, length_revComp,
            List.length_take_of_le (by omega : beta ≤ u.length)]
          dsimp [alpha, beta, mSyn]; omega
        rw [hsp, drop_take_mid ((revComp u).take alpha)
          (((revComp u).drop alpha) ++ nu ++ (u.take beta)) _ alpha mSyn
          (by rw [htl]) (by rw [htl, hml])]
        rw [htl, Nat.sub_self, List.drop_zero, List.take_of_length_le (by rw [hml])]
      rw [hgg_slice, hgs_slice]
      simp only [List.count_append, count_false_revComp, hA]
      have hAc : A.count false ≤ d := by rw [← hA]; exact List.count_le_length
      omega
    · let beta := y j - (3 * d + u.length + nu.length)
      let alpha := y j + m - g.length - d
      have hbeta : beta < u.length := by dsimp [beta]; omega
      have halpha : alpha < u.length := by dsimp [alpha]; omega
      have hpi_j : pi (y j) = u.length + nu.length + beta := by
        dsimp [pi, beta]; split <;> omega
      have hru_sp : revComp u = (revComp u).take alpha ++ (revComp u).drop alpha :=
        (List.take_append_drop alpha (revComp u)).symm
      have hu_sp : u = u.take beta ++ u.drop beta := (List.take_append_drop beta u).symm
      have hgg_slice : (((g ++ g).drop (y j)).take m) =
          (u.drop beta) ++ B ++ revComp B ++ ((revComp u).take alpha) := by
        have hsp : g ++ g =
            (revComp B ++ revComp u ++ revComp A ++ nu ++ A ++ u.take beta) ++
            ((u.drop beta) ++ B ++ revComp B ++ ((revComp u).take alpha)) ++
            (((revComp u).drop alpha) ++ revComp A ++ nu ++ A ++ u ++ B) := by
          have hfirst : g =
              revComp B ++ revComp u ++ revComp A ++ nu ++ A ++
                (u.take beta ++ u.drop beta) ++ B := by
            dsimp [g]
            exact congrArg (· ++ B)
              (congrArg ((revComp B ++ revComp u ++ revComp A ++ nu ++ A) ++ ·) hu_sp)
          have hsecond : g =
              revComp B ++ ((revComp u).take alpha ++ (revComp u).drop alpha) ++
                revComp A ++ nu ++ A ++ u ++ B := by
            dsimp [g]
            exact congrArg (fun x => revComp B ++ x ++ revComp A ++ nu ++ A ++ u ++ B) hru_sp
          have hc := congrArg₂ (· ++ ·) hfirst hsecond
          simpa only [List.append_assoc] using hc
        have htl : (revComp B ++ revComp u ++ revComp A ++ nu ++ A ++ u.take beta).length = y j := by
          simp only [List.length_append, length_revComp, hA, hB,
            List.length_take_of_le (by omega : beta ≤ u.length)]
          dsimp [beta]; omega
        have hml : ((u.drop beta) ++ B ++ revComp B ++ ((revComp u).take alpha)).length = m := by
          simp only [List.length_append, List.length_drop, length_revComp, hB,
            List.length_take_of_le (by simp; omega : alpha ≤ (revComp u).length)]
          dsimp [alpha, beta]; omega
        rw [hsp, drop_take_mid
          (revComp B ++ revComp u ++ revComp A ++ nu ++ A ++ u.take beta)
          ((u.drop beta) ++ B ++ revComp B ++ ((revComp u).take alpha)) _ (y j) m
          (by rw [htl]) (by rw [htl, hml])]
        rw [htl, Nat.sub_self, List.drop_zero, List.take_of_length_le (by rw [hml])]
      have hgs_slice : (((gSyn ++ gSyn).drop (pi (y j))).take mSyn) =
          (u.drop beta) ++ ((revComp u).take alpha) := by
        rw [hpi_j]
        have hsp : gSyn ++ gSyn =
            (revComp u ++ nu ++ u.take beta) ++
            ((u.drop beta) ++ ((revComp u).take alpha)) ++
            (((revComp u).drop alpha) ++ nu ++ u) := by
          have hfirst : gSyn = revComp u ++ nu ++ (u.take beta ++ u.drop beta) := by
            dsimp [gSyn]; exact congrArg ((revComp u ++ nu) ++ ·) hu_sp
          have hsecond : gSyn = ((revComp u).take alpha ++ (revComp u).drop alpha) ++ nu ++ u := by
            dsimp [gSyn]; exact congrArg (fun x => x ++ nu ++ u) hru_sp
          have hc := congrArg₂ (· ++ ·) hfirst hsecond
          simpa only [List.append_assoc] using hc
        have htl : (revComp u ++ nu ++ u.take beta).length = u.length + nu.length + beta := by
          simp only [List.length_append, length_revComp,
            List.length_take_of_le (by omega : beta ≤ u.length)]
        have hml : ((u.drop beta) ++ ((revComp u).take alpha)).length = mSyn := by
          simp only [List.length_append, List.length_drop,
            List.length_take_of_le (by simp; omega : alpha ≤ (revComp u).length)]
          dsimp [alpha, beta, mSyn]; omega
        rw [hsp, drop_take_mid (revComp u ++ nu ++ u.take beta)
          ((u.drop beta) ++ ((revComp u).take alpha)) _ (u.length + nu.length + beta) mSyn
          (by rw [htl]) (by rw [htl, hml])]
        rw [htl, Nat.sub_self, List.drop_zero, List.take_of_length_le (by rw [hml])]
      rw [hgg_slice, hgs_slice]
      simp only [List.count_append, count_false_revComp, hB]
      have hBc : B.count false ≤ d := by rw [← hB]; exact List.count_le_length
      omega
  apply hSynOk mSyn hmSyn_range.1 hmSyn_range.2 (pi (y 0)) hpi0_lt
  intro j hj
  have hblk_g : ∀ r : Nat, r < 6 →
      ((((g ++ g) ++ (g ++ g)).drop (st + r * m)).take m) = ((g ++ g).drop (y r)).take m := by
    intro r hr
    change 1 ≤ g.length - 2 * m at hM_lo
    change st < g.length at hst
    have hb : (st + r * m) + m ≤ 4 * g.length := by
      have h1 : (r + 1) * m ≤ 6 * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.succ_mul] at h1; omega
    simpa [y] using g4_slice_eq_g2_mod g hg_pos (st + r * m) m (by omega) hb
  have hblk_syn : ∀ r : Nat, r < 6 →
      ((((gSyn ++ gSyn) ++ (gSyn ++ gSyn)).drop (pi (y 0) + r * mSyn)).take mSyn) =
        ((gSyn ++ gSyn).drop (pi (y r))).take mSyn := by
    intro r hr
    have hb : (pi (y 0) + r * mSyn) + mSyn ≤ 4 * gSyn.length := by
      have h1 : (r + 1) * mSyn ≤ 6 * mSyn := Nat.mul_le_mul_right mSyn (by omega)
      rw [Nat.succ_mul] at h1; omega
    have hmod := g4_slice_eq_g2_mod gSyn hgSyn_pos (pi (y 0) + r * mSyn) mSyn (by omega) hb
    rw [← hpi_iter r hr] at hmod
    exact hmod
  have hbs0 := hblk_syn 0 (by decide)
  simp only [Nat.zero_mul, Nat.add_zero] at hbs0
  change ((((gSyn ++ gSyn) ++ (gSyn ++ gSyn)).drop (pi (y 0) + j * mSyn)).take mSyn).count false =
    ((((gSyn ++ gSyn) ++ (gSyn ++ gSyn)).drop (pi (y 0))).take mSyn).count false
  rw [hblk_syn j hj, hbs0]
  have heq_g := hall j hj
  change ((((g ++ g) ++ (g ++ g)).drop (st + j * m)).take m).count false =
    ((((g ++ g) ++ (g ++ g)).drop st).take m).count false at heq_g
  have hb0 := hblk_g 0 (by decide)
  simp only [Nat.zero_mul, Nat.add_zero] at hb0
  rw [hblk_g j hj, hb0, hcnt_diff j hj, hcnt_diff 0 (by decide)] at heq_g
  omega

/-- Synthetic centered word `G_syn` for Regime 4 (`1 ≤ M ≤ 28`). -/
def midSynWord (W136 U_mid : List Bool) (nOdd kOdd : Bool) (s : Nat) : List Bool :=
  if nOdd then
    if kOdd then
      let u := (U_mid.drop s).take 111
      revComp u ++ [false] ++ u
    else
      let u := (U_mid.drop s).take 110
      revComp u ++ [false] ++ u
  else if kOdd then
    let u := (U_mid.drop s).take 111
    revComp u ++ u
  else
    let u := (U_mid.drop s).take 111
    let w0 := (W136.drop s).headD false
    revComp u ++ [w0, w0] ++ u

/-- **Main Structural Reduction Theorem (`n ≥ 280`)**:
For any `t ≥ 6`, `n ≥ 280`, and `s < 24` with `n / 2 + 24 ≤ |τ^t(0)|`, if `s` passes the Seam-1
check, the Seam-2 check on `U_end = (W.drop (n / 2 - 112)).take 136`, and the Midpoint check on
`U_mid = (W.drop ((n / 2) / 2 - 55)).take (if (n % 2 == 1) && !((n / 2) % 2 == 1) then 134 else 135)`,
then `(buildG W n s).map boolToFin2` avoids abelian `6`-powers cyclically. -/
theorem structural_reduction_ge_280 {t n s : Nat} (ht : 6 ≤ t) (hn : 280 ≤ n) (hs : s < 24)
    (hW : n / 2 + 24 ≤ (tauIter t [false]).length)
    (hSeam1 : AvoidsLinearAbelianSixUpTo 28
      (seam1Window ((tauIter 6 [false]).take 136) (n % 2 == 1) ((n / 2) % 2 == 1) s))
    (hSeam2 : AvoidsLinearAbelianSixUpTo 28
      (let U_end := ((tauIter t [false]).drop (n / 2 - 112)).take 136
       let Q := (U_end.drop s).take 112
       Q ++ revComp Q))
    (hMid :
      let midLen := if (n % 2 == 1) && !((n / 2) % 2 == 1) then 134 else 135
      let U_mid := ((tauIter t [false]).drop ((n / 2) / 2 - 55)).take midLen
      let gSyn := midSynWord ((tauIter 6 [false]).take 136) U_mid (n % 2 == 1) ((n / 2) % 2 == 1) s
      AvoidsCyclicAbelianSixInRange ((gSyn.length - 27) / 2) ((gSyn.length - 1) / 2) gSyn) :
    AvoidsAbelianPowersCyclically 6 ((buildG (tauIter t [false]) n s).map boolToFin2) := by
  let W := tauIter t [false]
  have hW_sk : s + n / 2 ≤ W.length := by dsimp [W]; omega
  let g := buildG W n s
  have hg_len : g.length = n := buildG_length W n s (by omega) hW_sk
  apply avoidsAbelianPowersCyclically_of_g4 g (by omega)
  rw [hg_len]
  have hk : 140 ≤ n / 2 := by omega
  intro m hm1 hmk st hst_g hall
  by_cases hm28 : m ≤ 28
  · exact regime1_short_periods ht hn hs hW_sk hSeam1 hSeam2 m hm1 hm28 st hst_g hall
  · by_cases hmk2 : m ≤ (n / 2) / 2
    · exact regime2_medium_periods ht hn hW_sk m (by omega) hmk2 st hst_g hall
    · by_cases hm2n : 2 * m = n
      · exact no_half_period_even hn hW_sk (by omega) m (by omega) hmk st hst_g hall
      · have hst : st < n := by rwa [← hg_len]
        have hm_lt_2n : 2 * m < n := by omega
        rcases large_period_alternation_and_bounds ht hn (@rfl _ W) hW_sk (by omega) hm_lt_2n hst
          hall with ⟨hM_le_28, hBlocks⟩
        dsimp only [g, W] at hW_sk hg_len hall hBlocks hMid
        rw [← tauIter_take_136_eq ht] at hMid
        generalize hW_gen : tauIter t [false] = Wv at hW hW_sk hg_len hall hBlocks hMid
        have hCutBounds : ∀ j : Nat, j < 6 →
            let yj := (st + j * m) % n
            ((yj < (buildGLPure Wv n s).length ∧
              (buildGLPure Wv n s).length + (buildGMid Wv n s).length < yj + m ∧
              (buildGLPure Wv n s).length - yj ≤
                (yj + m - ((buildGLPure Wv n s).length + (buildGMid Wv n s).length)) + 86 ∧
              (yj + m - ((buildGLPure Wv n s).length + (buildGMid Wv n s).length)) ≤
                ((buildGLPure Wv n s).length - yj) + 86)) ∨
            (((buildGLPure Wv n s).length + (buildGMid Wv n s).length < yj ∧ n < yj + m ∧
              n - yj ≤ (yj + m - n) + 85 ∧ (yj + m - n) ≤ (n - yj) + 85)) := by
          intro j hj
          rcases buildG_mode_len_identities Wv n s hn hW_sk with
            ⟨_, hsum, hmu_le, _, _, hm_props⟩
          rcases hm_props m hm_lt_2n with ⟨hm_le_Lp, hm_le_k, _⟩
          rcases hBlocks j hj with ⟨hd7, hcs⟩
          rcases hcs with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
          · left
            have hb := (buildG_seam1_block_bounds ht hn hW_gen.symm hW_sk ((st + j * m) % n) m
              hc1 hc2 (by omega)).1 hd7
            exact ⟨hc1, hc2, hb.1, hb.2⟩
          · right
            have hyj_lt : (st + j * m) % n < n := Nat.mod_lt _ (by omega)
            have hb := (buildG_seam2_block_bounds ht hn hW_gen.symm hW_sk ((st + j * m) % n) m
              hc1 hyj_lt hc2 (by omega)).1 hd7
            exact ⟨hc1, hc2, hb.1, hb.2⟩
        clear hBlocks hSeam1 hSeam2 hW_gen
        have hw_len : ((Wv.drop s).take (n / 2)).length = n / 2 := by simp; omega
        have hsplit3 : ∀ (xs : List Bool) (d uLen : Nat),
            xs = xs.take d ++ ((xs.drop d).take uLen) ++ xs.drop (d + uLen) := by
          intro xs d uLen
          rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
        by_cases hodd : (n % 2 == 1) = true
        · have hn_odd : n % 2 = 1 := beq_iff_eq.mp hodd
          let d := (n / 2) / 2 - 55
          let uLen := if ((n / 2) % 2 == 1) then 111 else 110
          have huLen_eq : 2 * d + uLen = n / 2 := by
            dsimp [d, uLen]
            by_cases hko : ((n / 2) % 2 == 1) = true
            · have : (n / 2) % 2 = 1 := beq_iff_eq.mp hko; simp [hko]; omega
            · have : (n / 2) % 2 ≠ 1 := fun he => hko (beq_iff_eq.mpr he); simp [hko]; omega
          let A := ((Wv.drop s).take (n / 2)).take d
          let u := (((Wv.drop s).take (n / 2)).drop d).take uLen
          let B := ((Wv.drop s).take (n / 2)).drop (d + uLen)
          have hA_len : A.length = d := by dsimp [A]; simp [hw_len]; omega
          have hB_len : B.length = d := by dsimp [B]; simp [hw_len]; omega
          have hu_len : u.length = uLen := by dsimp [u]; simp [hw_len]; omega
          have hw_3 : (Wv.drop s).take (n / 2) = A ++ u ++ B := hsplit3 _ d uLen
          have hg_eq : buildG Wv n s =
              revComp B ++ revComp u ++ revComp A ++ [false] ++ A ++ u ++ B := by
            unfold buildG; dsimp only
            simp only [hodd, ↓reduceIte]
            conv_lhs => rw [hw_3]
            simp [revComp_append, List.append_assoc]
          have hgSyn_eq : revComp u ++ [false] ++ u =
              midSynWord (Wv.take 136)
                ((Wv.drop ((n / 2) / 2 - 55)).take
                  (if (n % 2 == 1) && !((n / 2) % 2 == 1) then 134 else 135))
                (n % 2 == 1) ((n / 2) % 2 == 1) s := by
            unfold midSynWord
            by_cases hko : ((n / 2) % 2 == 1) = true
            · have hu_mid : u = ((((Wv.drop ((n / 2) / 2 - 55)).take 135).drop s).take 111) := by
                dsimp [u, d, uLen]; simp only [hko, ↓reduceIte]
                rw [List.drop_take, List.drop_drop, List.take_take]
                have hm1 : min 111 (n / 2 - ((n / 2) / 2 - 55)) = 111 := by omega
                rw [hm1, List.drop_take, List.drop_drop, List.take_take]
                have hm2 : min 111 (135 - s) = 111 := by omega
                rw [hm2, Nat.add_comm s ((n / 2) / 2 - 55)]
              simp [hodd, hko, hu_mid]
            · have hu_mid : u = ((((Wv.drop ((n / 2) / 2 - 55)).take 134).drop s).take 110) := by
                dsimp [u, d, uLen]; simp only [hko, Bool.false_eq_true, ↓reduceIte]
                rw [List.drop_take, List.drop_drop, List.take_take]
                have hm1 : min 110 (n / 2 - ((n / 2) / 2 - 55)) = 110 := by omega
                rw [hm1, List.drop_take, List.drop_drop, List.take_take]
                have hm2 : min 110 (134 - s) = 110 := by omega
                rw [hm2, Nat.add_comm s ((n / 2) / 2 - 55)]
              simp [hodd, hko, hu_mid]
          rw [← hgSyn_eq] at hMid
          have hLp_k : (buildGLPure Wv n s).length = n / 2 := by
            unfold buildGLPure; simp [hodd]; omega
          have hmu_1 : (buildGMid Wv n s).length = 1 := by unfold buildGMid; simp [hodd]
          have hgl_4 : (revComp B ++ revComp u ++ revComp A ++ [false] ++ A ++ u ++ B).length = n := by
            rw [← hg_eq, hg_len]
          apply fourPiece_deletion_sound A B u [false] d hA_len hB_len
            (by rw [hu_len]; dsimp [uLen]; split <;> decide)
            m st (by dsimp [d]; omega) (by rw [hgl_4]; omega) (by rw [hgl_4]; omega)
            (by rw [hgl_4]; exact hst) hMid
          · intro j hj
            dsimp only
            rw [hgl_4]
            have hcb := hCutBounds j hj
            dsimp only at hcb
            rw [hLp_k, hmu_1] at hcb
            rcases hcb with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
            · left; rw [hu_len]; simp only [List.length_singleton]; dsimp [d, uLen] at *
              by_cases hko : ((n / 2) % 2 == 1) = true
              · have : (n / 2) % 2 = 1 := beq_iff_eq.mp hko; simp [hko] at *; omega
              · have : (n / 2) % 2 ≠ 1 := fun he => hko (beq_iff_eq.mpr he); simp [hko] at *; omega
            · right; rw [hu_len]; simp only [List.length_singleton]; dsimp [d, uLen] at *
              by_cases hko : ((n / 2) % 2 == 1) = true
              · have : (n / 2) % 2 = 1 := beq_iff_eq.mp hko; simp [hko] at *; omega
              · have : (n / 2) % 2 ≠ 1 := fun he => hko (beq_iff_eq.mpr he); simp [hko] at *; omega
          · intro j hj; dsimp only; rw [← hg_eq]; exact hall j hj
        · have hn_ev : n % 2 = 0 := by
            have : n % 2 ≠ 1 := fun he => hodd (beq_iff_eq.mpr he)
            omega
          by_cases hkodd : ((n / 2) % 2 == 1) = true
          · have hk_odd : (n / 2) % 2 = 1 := beq_iff_eq.mp hkodd
            let d := (n / 2) / 2 - 55
            have huLen_eq : 2 * d + 111 = n / 2 := by dsimp [d]; omega
            let A := ((Wv.drop s).take (n / 2)).take d
            let u := (((Wv.drop s).take (n / 2)).drop d).take 111
            let B := ((Wv.drop s).take (n / 2)).drop (d + 111)
            have hA_len : A.length = d := by dsimp [A]; simp [hw_len]; omega
            have hB_len : B.length = d := by dsimp [B]; simp [hw_len]; omega
            have hu_len : u.length = 111 := by dsimp [u]; simp [hw_len]; omega
            have hw_3 : (Wv.drop s).take (n / 2) = A ++ u ++ B := hsplit3 _ d 111
            have hg_eq : buildG Wv n s =
                revComp B ++ revComp u ++ revComp A ++ [] ++ A ++ u ++ B := by
              unfold buildG; dsimp only
              simp only [hodd, Bool.false_eq_true, hkodd, ↓reduceIte]
              conv_lhs => rw [hw_3]
              simp [revComp_append, List.append_assoc]
            have hu_mid : u = ((((Wv.drop ((n / 2) / 2 - 55)).take 135).drop s).take 111) := by
              dsimp [u, d]
              rw [List.drop_take, List.drop_drop, List.take_take]
              have hm1 : min 111 (n / 2 - ((n / 2) / 2 - 55)) = 111 := by omega
              rw [hm1, List.drop_take, List.drop_drop, List.take_take]
              have hm2 : min 111 (135 - s) = 111 := by omega
              rw [hm2, Nat.add_comm s ((n / 2) / 2 - 55)]
            have hgSyn_eq : revComp u ++ [] ++ u =
                midSynWord (Wv.take 136)
                  ((Wv.drop ((n / 2) / 2 - 55)).take
                    (if (n % 2 == 1) && !((n / 2) % 2 == 1) then 134 else 135))
                  (n % 2 == 1) ((n / 2) % 2 == 1) s := by
              unfold midSynWord
              simp [hodd, hkodd, hu_mid]
            rw [← hgSyn_eq] at hMid
            have hLp_k : (buildGLPure Wv n s).length = n / 2 := by
              unfold buildGLPure; simp [hodd, hkodd]; omega
            have hmu_0 : (buildGMid Wv n s).length = 0 := by
              unfold buildGMid; simp [hodd, hkodd]
            have hgl_4 : (revComp B ++ revComp u ++ revComp A ++ [] ++ A ++ u ++ B).length = n := by
              rw [← hg_eq, hg_len]
            apply fourPiece_deletion_sound A B u [] d hA_len hB_len (by rw [hu_len]; decide)
              m st (by dsimp [d]; omega) (by rw [hgl_4]; omega) (by rw [hgl_4]; omega)
              (by rw [hgl_4]; exact hst) hMid
            · intro j hj
              dsimp only
              rw [hgl_4]
              have hcb := hCutBounds j hj
              dsimp only at hcb
              rw [hLp_k, hmu_0] at hcb
              rcases hcb with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
              · left; rw [hu_len]; simp only [List.length_nil]; dsimp [d] at *; omega
              · right; rw [hu_len]; simp only [List.length_nil]; dsimp [d] at *; omega
            · intro j hj; dsimp only; rw [← hg_eq]; exact hall j hj
          · have hk_ev : (n / 2) % 2 = 0 := by
              have : (n / 2) % 2 ≠ 1 := fun he => hkodd (beq_iff_eq.mpr he)
              omega
            let d := (n / 2) / 2 - 56
            have huLen_eq : 2 * d + 111 = n / 2 - 1 := by dsimp [d]; omega
            set w := (Wv.drop s).take (n / 2)
            let w0 := w.headD false
            let w1 := w.drop 1
            have hw1_len : w1.length = n / 2 - 1 := by dsimp [w1]; simp [hw_len]
            have hw_cons : w = [w0] ++ w1 := by
              have hw_ne : 0 < w.length := by omega
              cases hwc : w with
              | nil => simp [hwc] at hw_ne
              | cons b bs =>
                  have hb : b = w0 := by simp [w0, hwc]
                  have hbs : bs = w1 := by simp [w1, hwc]
                  rw [hb, hbs]; rfl
            let A := w1.take d
            let u := (w1.drop d).take 111
            let B := w1.drop (d + 111)
            have hA_len : A.length = d := by dsimp [A]; simp [hw1_len]; omega
            have hB_len : B.length = d := by dsimp [B]; simp [hw1_len]; omega
            have hu_len : u.length = 111 := by dsimp [u]; simp [hw1_len]; omega
            have hw1_3 : w1 = A ++ u ++ B := hsplit3 w1 d 111
            have htake_rc : (revComp w).take (n / 2 - 1) = revComp w1 := by
              have ht := revComp_take_eq_revComp_drop w (n / 2 - 1) (by omega)
              rw [hw_len] at ht
              have hsub : n / 2 - (n / 2 - 1) = 1 := by omega
              rwa [hsub] at ht
            have hg_eq : buildG Wv n s =
                revComp B ++ revComp u ++ revComp A ++ [w0, w0] ++ A ++ u ++ B := by
              unfold buildG; dsimp only
              simp only [hodd, Bool.false_eq_true, hkodd, ↓reduceIte]
              change ((revComp w).take (n / 2 - 1)) ++ [w0] ++ w = _
              rw [htake_rc, hw_cons, hw1_3]
              simp [revComp_append, List.append_assoc]
            have hw0_eq : w0 = ((Wv.take 136).drop s).headD false := by
              have hs_lt : s < Wv.length := by omega
              have hs_136 : s < (Wv.take 136).length := by simp; omega
              have hget1 : (Wv.drop s).take (n / 2) =
                  Wv[s]'hs_lt :: ((Wv.drop (s + 1)).take (n / 2 - 1)) := by
                have hk1 : n / 2 = (n / 2 - 1) + 1 := by omega
                conv_lhs => rw [hk1, drop_eq_getElem_cons Wv s hs_lt, List.take_succ_cons]
              have hget2 : (Wv.take 136).drop s =
                  (Wv.take 136)[s]'hs_136 :: ((Wv.take 136).drop (s + 1)) :=
                drop_eq_getElem_cons (Wv.take 136) s hs_136
              dsimp [w0, w]
              rw [hget1, hget2, List.getElem_take]; rfl
            have hu_mid : u = ((((Wv.drop ((n / 2) / 2 - 55)).take 135).drop s).take 111) := by
              dsimp [u, w1, w, d]
              rw [List.drop_take, List.drop_drop, List.drop_take, List.drop_drop, List.take_take]
              have hm1 : min 111 (n / 2 - 1 - ((n / 2) / 2 - 56)) = 111 := by omega
              rw [hm1, List.drop_take, List.drop_drop, List.take_take]
              have hm2 : min 111 (135 - s) = 111 := by omega
              have hidx : s + 1 + ((n / 2) / 2 - 56) = (n / 2) / 2 - 55 + s := by omega
              rw [hm2, hidx]
            have hgSyn_eq : revComp u ++ [w0, w0] ++ u =
                midSynWord (Wv.take 136)
                  ((Wv.drop ((n / 2) / 2 - 55)).take
                    (if (n % 2 == 1) && !((n / 2) % 2 == 1) then 134 else 135))
                  (n % 2 == 1) ((n / 2) % 2 == 1) s := by
              unfold midSynWord
              simp [hodd, hkodd, hu_mid, hw0_eq]
            rw [← hgSyn_eq] at hMid
            have hLp_km1 : (buildGLPure Wv n s).length = n / 2 - 1 := by
              unfold buildGLPure; simp [hodd, hkodd]; omega
            have hmu_1 : (buildGMid Wv n s).length = 1 := by
              unfold buildGMid; simp [hodd, hkodd]
            have hgl_4 : (revComp B ++ revComp u ++ revComp A ++ [w0, w0] ++ A ++ u ++ B).length = n := by
              rw [← hg_eq, hg_len]
            apply fourPiece_deletion_sound A B u [w0, w0] d hA_len hB_len (by rw [hu_len]; decide)
              m st (by dsimp [d]; omega) (by rw [hgl_4]; omega) (by rw [hgl_4]; omega)
              (by rw [hgl_4]; exact hst) hMid
            · intro j hj
              dsimp only
              rw [hgl_4]
              have hcb := hCutBounds j hj
              dsimp only at hcb
              rw [hLp_km1, hmu_1] at hcb
              rcases hcb with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
              · left; rw [hu_len]; simp only [List.length_cons, List.length_nil]
                dsimp [d] at *; omega
              · right; rw [hu_len]; simp only [List.length_cons, List.length_nil]
                dsimp [d] at *; omega
            · intro j hj; dsimp only; rw [← hg_eq]; exact hall j hj

end TruthMines.Results.CyclicAbelianPowers
