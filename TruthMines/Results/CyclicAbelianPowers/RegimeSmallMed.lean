module

public import TruthMines.Results.CyclicAbelianPowers.Construction

/-!
# Short and Medium Period Regimes (`1 ≤ m ≤ ⌊k / 2⌋`) for `n ≥ 280`

Establishes prefix stabilization of `τ^t(0)` (`t ≥ 6`), the `G^4` blockwise reformulation of cyclic
abelian `6`-power avoidance, and the first two asymptotic period regimes for `G = buildG W n s`
(`W = τ^t(0)`, `t ≥ 6`, `n ≥ 280`, `k = n / 2 ≥ 140`, `s < 24`, `s + k ≤ |W|`):

1. **Regime 1 (`1 ≤ m ≤ 28`)**: Every cyclic abelian `6`-power of period `m ≤ 28` occurs as a
   contiguous subword of either the length-`(224 + |μ|)` window around Seam 1 (determined solely by
   `(τ^6(0)).take 136`, the parities of `n` and `k`, and `s`) or the length-`224` window
   `Q ++ revComp Q` around Seam 2 (`Q = ((U_end.drop s).take 112)` with
   `U_end = (W.drop (k - 112)).take 136`).
2. **Regime 2 (`29 ≤ m ≤ k / 2`)**: Unconditionally impossible for every shift `s`, by combining
   abelian `4`-freeness of `w` and `L_pure` with opposite-sign discrepancies (`Δ ≥ 1` on `w` versus
   `Δ ≤ -1` on `L_pure`) on flanking blocks of length `m ≥ 29`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CyclicAbelianPowers

/-! ## Prefix Stabilization of `τ^t([false])` -/

theorem isPrefix_tau {u v : List Bool} (h : u <+: v) : tau u <+: tau v := by
  rcases h with ⟨rest, rfl⟩
  exact ⟨tau rest, (tau_append u rest).symm⟩

theorem isPrefix_tauIter :
    ∀ (a : Nat) {u v : List Bool}, u <+: v → tauIter a u <+: tauIter a v
  | 0, _, _, h => h
  | a + 1, _, _, h => isPrefix_tau (isPrefix_tauIter a h)

theorem false_prefix_tauIter : ∀ r : Nat, [false] <+: tauIter r [false]
  | 0 => List.prefix_refl [false]
  | r + 1 => by
      have h1 : [false] <+: tau [false] := ⟨[true, false, false], rfl⟩
      have h2 : tau [false] <+: tau (tauIter r [false]) := isPrefix_tau (false_prefix_tauIter r)
      exact h1.trans h2

theorem tauIter_prefix_of_le {a b : Nat} (hab : a ≤ b) :
    tauIter a [false] <+: tauIter b [false] := by
  have heq : b = a + (b - a) := by omega
  rw [heq, tauIter_add]
  exact isPrefix_tauIter a (false_prefix_tauIter (b - a))

theorem length_tauIter_ge :
    ∀ t : Nat, 3 ^ t ≤ (tauIter t [false]).length
  | 0 => by simp [tauIter]
  | t + 1 => by
      simp only [tauIter]
      rw [tau_length]
      have ih := length_tauIter_ge t
      rw [Nat.pow_succ]
      omega

theorem tauIter_take_136_eq {t : Nat} (ht : 6 ≤ t) :
    (tauIter t [false]).take 136 = (tauIter 6 [false]).take 136 := by
  rcases tauIter_prefix_of_le ht with ⟨rest, hrest⟩
  rw [← hrest]
  have hlen : 136 ≤ (tauIter 6 [false]).length := by
    have h6 := length_tauIter_ge 6
    omega
  exact List.take_append_of_le_length hlen

/-! ## Subword Discrepancy Bounds for `L_pure` and `w` -/

theorem revComp_factor_delta_le_three {t : Nat} (ht : 5 ≤ t) {v w : List Bool}
    (hw : IsSubword w (tauIter t [false])) (hv : IsSubword v (revComp w)) :
    delta v ≤ 3 := by
  have hrv : IsSubword (revComp v) w := isSubword_revComp_iff.mp hv
  have hd : (-3 : Int) ≤ delta (revComp v) :=
    tauIter_factor_delta_ge_neg_three ht (hrv.trans hw)
  rw [delta_revComp] at hd
  omega

theorem revComp_factor_delta_le_neg_one {t : Nat} (ht : 5 ≤ t) {v w : List Bool}
    (hw : IsSubword w (tauIter t [false])) (hv : IsSubword v (revComp w))
    (hlen : 29 ≤ v.length) :
    delta v ≤ -1 := by
  have hrv : IsSubword (revComp v) w := isSubword_revComp_iff.mp hv
  have hd : (1 : Int) ≤ delta (revComp v) :=
    tauIter_factor_delta_ge_one ht (hrv.trans hw) (by simpa using hlen)
  rw [delta_revComp] at hd
  omega

theorem revComp_factor_delta_le_neg_six {t : Nat} (ht : 5 ≤ t) {v w : List Bool}
    (hw : IsSubword w (tauIter t [false])) (hv : IsSubword v (revComp w))
    (hlen : 64 ≤ v.length) :
    delta v ≤ -6 := by
  have hrv : IsSubword (revComp v) w := isSubword_revComp_iff.mp hv
  have hd : (6 : Int) ≤ delta (revComp v) :=
    tauIter_factor_delta_ge_six ht (hrv.trans hw) (by simpa using hlen)
  rw [delta_revComp] at hd
  omega

/-! ## Finite Avoidance Predicates and `G^4` Reduction -/

/-- `AvoidsLinearAbelianSixUpTo maxM xs` holds when `xs` contains no contiguous abelian `6`-power
of any period `1 ≤ m ≤ maxM`. -/
def AvoidsLinearAbelianSixUpTo (maxM : Nat) (xs : List Bool) : Prop :=
  ∀ m : Nat, 1 ≤ m → m ≤ maxM →
    ∀ st : Nat, st + 6 * m ≤ xs.length →
      ¬ ∀ j : Nat, j < 6 →
          ((xs.drop (st + j * m)).take m).count false = ((xs.drop st).take m).count false

/-- `AvoidsCyclicAbelianSixInRange mLo mHi g` holds when `g^4` contains no 6-block abelian
`6`-power starting at `st < g.length` with period `mLo ≤ m ≤ mHi`. -/
def AvoidsCyclicAbelianSixInRange (mLo mHi : Nat) (g : List Bool) : Prop :=
  let g4 := (g ++ g) ++ (g ++ g)
  ∀ m : Nat, mLo ≤ m → m ≤ mHi →
    ∀ st : Nat, st < g.length →
      ¬ ∀ j : Nat, j < 6 →
          ((g4.drop (st + j * m)).take m).count false = ((g4.drop st).take m).count false

theorem avoidsAbelianPowersCyclically_of_g4 (g : List Bool) (hg : 0 < g.length)
    (hall : AvoidsCyclicAbelianSixInRange 1 (g.length / 2) g) :
    AvoidsAbelianPowersCyclically 6 (g.map boolToFin2) := by
  have hgm : 0 < (g.map boolToFin2).length := by simp [hg]
  rw [avoidsAbelianPowersCyclically_iff_half_period 6 (by decide) (g.map boolToFin2) hgm]
  simp only [List.length_map]
  set g4 := (g ++ g) ++ (g ++ g)
  have hg4_len : g4.length = 4 * g.length := by simp [g4]; omega
  have hrep : g4 = (List.replicate 4 g).flatten := by
    simp [g4, List.replicate, List.append_assoc]
  intro m hm1 hm2 st hst hper
  apply hall m hm1 hm2 st hst
  intro j hj
  have hsub : ∀ r : Nat, r < 6 →
      (((g4.drop (st + r * m)).take m).map boolToFin2) =
        sliceInfinite (periodicWord (g.map boolToFin2) hgm) (st + r * m) m := by
    intro r hr
    have hrm_le : (st + r * m) + m ≤ g4.length := by
      rw [hg4_len]
      have h1 : (r + 1) * m ≤ 6 * (g.length / 2) := Nat.mul_le_mul (by omega) hm2
      rw [Nat.succ_mul] at h1; omega
    apply List.ext_getElem
    · simp; omega
    · intro idx _ hidx2
      have hidx_m : idx < m := by simp at hidx2; exact hidx2
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop,
        sliceInfinite, List.getElem_range, periodicWord, List.length_map]
      have hlt_rep : (st + r * m) + idx < ((List.replicate 4 g).flatten).length := by
        rw [← hrep]; omega
      have hget := replicate_flatten_getElem g hg 4 ((st + r * m) + idx) hlt_rep
      exact congrArg boolToFin2 (by simpa [hrep] using hget)
  have hsj := hsub j hj
  have hs0 := hsub 0 (by decide)
  simp only [Nat.zero_mul, Nat.add_zero] at hs0
  have hcnt : (sliceInfinite (periodicWord (g.map boolToFin2) hgm) (st + j * m) m).count 0 =
      (sliceInfinite (periodicWord (g.map boolToFin2) hgm) st m).count 0 := (hper j hj) 0
  rw [← hsj, ← hs0, count_zero_map_boolToFin2, count_zero_map_boolToFin2] at hcnt
  exact hcnt

/-! ## Universal `drop`/`take` Extraction and Periodic `G^4 → G^2` Reduction -/

theorem drop_take_mid {α : Type} (L M R : List α) (i len : Nat)
    (h1 : L.length ≤ i) (h2 : i + len ≤ L.length + M.length) :
    ((L ++ M ++ R).drop i).take len = (M.drop (i - L.length)).take len := by
  rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le h1, List.nil_append,
    List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem g4_slice_eq_g2_mod {α : Type} (g : List α) (hg : 0 < g.length)
    (x len : Nat) (hlen : len ≤ g.length) (hbound : x + len ≤ 4 * g.length) :
    ((((g ++ g) ++ (g ++ g)).drop x).take len) = (((g ++ g).drop (x % g.length)).take len) := by
  by_cases hlen0 : len = 0
  · subst hlen0; simp
  · let q := x / g.length
    let y := x % g.length
    have hy : y < g.length := Nat.mod_lt x hg
    have hx : x = q * g.length + y := by
      have hd := Nat.div_add_mod x g.length
      rw [Nat.mul_comm] at hd
      dsimp [q, y]; omega
    have hq : q < 4 := by
      by_contra hge
      have h4 : 4 * g.length ≤ q * g.length := Nat.mul_le_mul_right g.length (by omega)
      omega
    change ((((g ++ g) ++ (g ++ g)).drop x).take len) = (((g ++ g).drop y).take len)
    rw [hx]
    match q, hq with
    | 0, _ =>
        simp only [Nat.zero_mul, Nat.zero_add]
        have hm := drop_take_mid ([] : List α) (g ++ g) (g ++ g) y len (by simp)
          (by simp; omega)
        simpa using hm
    | 1, _ =>
        simp only [Nat.one_mul]
        have hassoc : (g ++ g) ++ (g ++ g) = g ++ (g ++ g) ++ g := by simp [List.append_assoc]
        rw [hassoc]
        have hm := drop_take_mid g (g ++ g) g (g.length + y) len (by omega)
          (by simp; omega)
        have hsub : g.length + y - g.length = y := by omega
        simpa [hsub] using hm
    | 2, _ =>
        have hassoc : (g ++ g) ++ (g ++ g) = (g ++ g) ++ (g ++ g) ++ [] := by simp
        rw [hassoc]
        have hm := drop_take_mid (g ++ g) (g ++ g) ([] : List α) (2 * g.length + y) len
          (by simp; omega) (by simp; omega)
        have hlen2 : (g ++ g).length = 2 * g.length := by simp; omega
        rw [hlen2] at hm
        have hsub : 2 * g.length + y - 2 * g.length = y := by omega
        simpa [hsub] using hm
    | 3, _ =>
        have hyn : y + len ≤ g.length := by omega
        have hassoc : (g ++ g) ++ (g ++ g) = ((g ++ g) ++ g) ++ g ++ [] := by
          simp [List.append_assoc]
        rw [hassoc]
        have hm1 := drop_take_mid ((g ++ g) ++ g) g ([] : List α) (3 * g.length + y) len
          (by simp; omega) (by simp; omega)
        have hlen3 : ((g ++ g) ++ g).length = 3 * g.length := by simp; omega
        rw [hlen3] at hm1
        have hsub : 3 * g.length + y - 3 * g.length = y := by omega
        rw [hsub] at hm1
        have hm2 := drop_take_mid ([] : List α) g g y len (by simp) (by simp; omega)
        simp only [List.nil_append, List.length_nil, Nat.sub_zero] at hm2
        rw [hm1, ← hm2]

theorem four_blocks_subword_power (L M R : List Bool) (x m : Nat) (hm : 1 ≤ m)
    (h1 : L.length ≤ x) (h2 : x + 4 * m ≤ L.length + M.length)
    (heq : ∀ j : Nat, j < 4 →
      (((L ++ M ++ R).drop (x + j * m)).take m).count false =
        (((L ++ M ++ R).drop x).take m).count false) :
    HasAbelianPowerSubword 4 M := by
  refine ⟨m, x - L.length, hm, by omega, fun j hj => ?_⟩
  have hslice : ∀ r : Nat, r < 4 →
      (((L ++ M ++ R).drop (x + r * m)).take m) =
        (M.drop ((x - L.length) + r * m)).take m := by
    intro r hr
    have hr_le : x + r * m + m ≤ L.length + M.length := by
      have hmul : (r + 1) * m ≤ 4 * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.succ_mul] at hmul; omega
    rw [drop_take_mid L M R (x + r * m) m (by omega) hr_le]
    congr 2; omega
  have hsj := hslice j hj
  have hs0 := hslice 0 (by decide)
  simp only [Nat.zero_mul, Nat.add_zero] at hs0
  rw [← hsj, ← hs0]
  exact heq j hj

/-! ## Seam-1 and Seam-2 Local Windows and Regime 1 (`1 ≤ m ≤ 28`) -/

/-- Local Seam-1 window of length `224 + |μ|` constructed from the 136-bit prefix `W136` of
`τ^6(0)`, parity flags `nOdd = (n % 2 == 1)` and `kOdd = ((n / 2) % 2 == 1)`, and shift `s < 24`. -/
def seam1Window (W136 : List Bool) (nOdd kOdd : Bool) (s : Nat) : List Bool :=
  let p112 := (W136.drop s).take 112
  if nOdd then
    revComp p112 ++ [false] ++ p112
  else if kOdd then
    revComp p112 ++ p112
  else
    let w0 := (W136.drop s).headD false
    let p112s1 := (W136.drop (s + 1)).take 112
    revComp p112s1 ++ [w0] ++ p112

theorem revComp_drop_eq_revComp_take (w : List Bool) (r : Nat) (hr : r ≤ w.length) :
    (revComp w).drop (w.length - r) = revComp (w.take r) := by
  have hr2 : (w.length - r) + r ≤ (revComp w).length := by simp; omega
  have hdt : (revComp w).drop (w.length - r) =
      (((revComp w).drop (w.length - r)).take r) := by
    rw [List.take_of_length_le (by simp; omega)]
  rw [hdt]
  unfold revComp
  rw [← List.map_drop, ← List.map_take]
  congr 1
  have hrev := reverse_drop_take w 0 r (by omega)
  simp only [List.drop_zero, Nat.zero_add] at hrev
  exact hrev.symm

theorem revComp_take_eq_revComp_drop (w : List Bool) (r : Nat) (hr : r ≤ w.length) :
    (revComp w).take r = revComp (w.drop (w.length - r)) := by
  have h1 := revComp_drop_eq_revComp_take (revComp w) r (by simp [hr])
  rw [length_revComp, revComp_revComp] at h1
  have h2 := congrArg revComp h1
  rw [revComp_revComp] at h2
  exact h2.symm

theorem buildG_seam1_slice (W : List Bool) (n s : Nat) (hn : 280 ≤ n) (hs : s < 24)
    (hW : s + n / 2 ≤ W.length) :
    let Lp := buildGLPure W n s
    let mu := buildGMid W n s
    let g := buildG W n s
    (((g ++ g).drop (Lp.length - 112)).take (224 + mu.length)) =
      seam1Window (W.take 136) (n % 2 == 1) ((n / 2) % 2 == 1) s := by
  dsimp only
  set k := n / 2
  have hk : 140 ≤ k := by omega
  set w := (W.drop s).take k
  have hw_len : w.length = k := by simp [w]; omega
  have hW136 : 136 ≤ W.length := by omega
  have hp112 : w.take 112 = ((W.take 136).drop s).take 112 := by
    dsimp [w]
    rw [List.take_take]
    have hm : min 112 k = 112 := by omega
    rw [hm, List.drop_take]
    have hm2 : min 112 (136 - s) = 112 := by omega
    rw [List.take_take, hm2]
  rw [buildG_eq_parts]
  set Lp := buildGLPure W n s
  set mu := buildGMid W n s
  have hLp_ge : 112 ≤ Lp.length := by
    unfold Lp buildGLPure
    dsimp only
    split
    · simp; omega
    · split <;> (simp; omega)
  have hR_eq : buildGRPure W n s = w := rfl
  rw [hR_eq]
  have hmid : (((Lp ++ mu ++ w) ++ (Lp ++ mu ++ w)).drop
      (Lp.length - 112)).take (224 + mu.length) =
      (Lp.drop (Lp.length - 112)) ++ mu ++ (w.take 112) := by
    have hassoc : (Lp ++ mu ++ w) ++ (Lp ++ mu ++ w) =
        (Lp.take (Lp.length - 112)) ++
          ((Lp.drop (Lp.length - 112)) ++ mu ++ (w.take 112)) ++
          ((w.drop 112) ++ (Lp ++ mu ++ w)) := by
      have hfirst : Lp ++ mu ++ w =
          (Lp.take (Lp.length - 112) ++ Lp.drop (Lp.length - 112)) ++ mu ++
            (w.take 112 ++ w.drop 112) := by
        conv_lhs => rw [← List.take_append_drop (Lp.length - 112) Lp, ← List.take_append_drop 112 w]
      have hc := congrArg₂ (· ++ ·) hfirst (@rfl _ (Lp ++ mu ++ w))
      simpa only [List.append_assoc] using hc
    rw [hassoc]
    have htl : (Lp.take (Lp.length - 112)).length = Lp.length - 112 := by simp
    have hml : ((Lp.drop (Lp.length - 112)) ++ mu ++ (w.take 112)).length = 224 + mu.length := by
      simp [hw_len]; omega
    rw [drop_take_mid (Lp.take (Lp.length - 112))
      ((Lp.drop (Lp.length - 112)) ++ mu ++ (w.take 112)) _
      (Lp.length - 112) (224 + mu.length) (by omega) (by rw [htl, hml])]
    rw [htl, Nat.sub_self, List.drop_zero, ← hml, List.take_length]
  rw [hmid]
  unfold Lp mu buildGLPure buildGMid seam1Window
  change (if (n % 2 == 1) = true then revComp w
      else if (k % 2 == 1) = true then revComp w else (revComp w).take (k - 1)).drop
        ((if (n % 2 == 1) = true then revComp w
          else if (k % 2 == 1) = true then revComp w else (revComp w).take (k - 1)).length - 112) ++
      (if (n % 2 == 1) = true then [false]
        else if (k % 2 == 1) = true then [] else [w.headD false]) ++ w.take 112 = _
  by_cases h1 : (n % 2 == 1) = true
  · simp only [h1, ↓reduceIte, length_revComp, hw_len]
    have hrd := revComp_drop_eq_revComp_take w 112 (by omega)
    rw [hw_len] at hrd
    rw [hrd, hp112]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (k % 2 == 1) = true
    · simp only [h2, ↓reduceIte, List.append_nil, length_revComp, hw_len]
      have hrd := revComp_drop_eq_revComp_take w 112 (by omega)
      rw [hw_len] at hrd
      rw [hrd, hp112]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have hw0 : w.headD false = ((W.take 136).drop s).headD false := by
        have hs_lt : s < W.length := by omega
        have hs_136 : s < (W.take 136).length := by simp; omega
        have hget1 : (W.drop s).take k = W[s]'hs_lt :: ((W.drop (s + 1)).take (k - 1)) := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk1, drop_eq_getElem_cons W s hs_lt, List.take_succ_cons]
        have hget2 : (W.take 136).drop s =
            (W.take 136)[s]'hs_136 :: ((W.take 136).drop (s + 1)) :=
          drop_eq_getElem_cons (W.take 136) s hs_136
        dsimp [w]
        rw [hget1, hget2, List.getElem_take]
        rfl
      have hbw_drop : (((revComp w).take (k - 1)).drop (((revComp w).take (k - 1)).length - 112)) =
          revComp (((W.take 136).drop (s + 1)).take 112) := by
        have hlt : ((revComp w).take (k - 1)).length = k - 1 := by simp [hw_len]
        rw [hlt]
        have hkm1 : revComp (w.drop 1) = (revComp w).take (k - 1) := by
          have ht := revComp_take_eq_revComp_drop w (k - 1) (by omega)
          rw [hw_len] at ht
          have hsub : k - (k - 1) = 1 := by omega
          rw [hsub] at ht
          exact ht.symm
        rw [← hkm1]
        have hwd1_len : (w.drop 1).length = k - 1 := by simp [hw_len]
        have hrd := revComp_drop_eq_revComp_take (w.drop 1) 112 (by omega)
        rw [hwd1_len] at hrd
        rw [hrd]
        congr 1
        dsimp [w]
        rw [List.drop_take, List.drop_drop, List.take_take]
        have hm1 : min 112 (k - 1) = 112 := by omega
        rw [hm1, List.drop_take, List.take_take]
        have hm2 : min 112 (136 - (s + 1)) = 112 := by omega
        rw [hm2]
      rw [hbw_drop, hw0, hp112]

theorem buildG_seam2_slice (W : List Bool) (n s : Nat) (hn : 280 ≤ n) (hs : s < 24)
    (hW : s + n / 2 ≤ W.length) :
    let k := n / 2
    let U_end := (W.drop (k - 112)).take 136
    let Q := (U_end.drop s).take 112
    let g := buildG W n s
    (((g ++ g).drop (n - 112)).take 224) = Q ++ revComp Q := by
  dsimp only
  set k := n / 2
  have hk : 140 ≤ k := by omega
  set w := (W.drop s).take k
  have hw_len : w.length = k := by simp [w]; omega
  set Lp := buildGLPure W n s
  set mu := buildGMid W n s
  have hg_len : (buildG W n s).length = n := buildG_length W n s (by omega) hW
  rw [buildG_eq_parts] at hg_len ⊢
  have hR : buildGRPure W n s = w := rfl
  rw [hR] at hg_len ⊢
  have hQ : w.drop (k - 112) = (((W.drop (k - 112)).take 136).drop s).take 112 := by
    dsimp [w]
    rw [List.drop_take, List.drop_drop]
    have hsub : k - (k - 112) = 112 := by omega
    rw [hsub, List.drop_take, List.drop_drop, List.take_take]
    have hm : min 112 (136 - s) = 112 := by omega
    rw [hm, Nat.add_comm s (k - 112)]
  have hLp_take : Lp.take 112 = revComp (w.drop (k - 112)) := by
    have hrt := revComp_take_eq_revComp_drop w 112 (by omega)
    rw [hw_len] at hrt
    unfold Lp buildGLPure
    change (if (n % 2 == 1) = true then revComp w
      else if (k % 2 == 1) = true then revComp w else (revComp w).take (k - 1)).take 112 = _
    by_cases h1 : (n % 2 == 1) = true
    · simp [h1, hrt]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (k % 2 == 1) = true
      · simp [h2, hrt]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, List.take_take]
        have hm : min 112 (k - 1) = 112 := by omega
        rw [hm, hrt]
  have hLp_ge : 112 ≤ Lp.length := by
    unfold Lp buildGLPure
    dsimp only
    split
    · simp; omega
    · split <;> (simp; omega)
  have hsplit : (Lp ++ mu ++ w) ++ (Lp ++ mu ++ w) =
      (Lp ++ mu ++ w.take (k - 112)) ++ (w.drop (k - 112) ++ Lp.take 112) ++
        (Lp.drop 112 ++ mu ++ w) := by
    have hfirst : Lp ++ mu ++ w = Lp ++ mu ++ (w.take (k - 112) ++ w.drop (k - 112)) := by
      conv_lhs => rw [← List.take_append_drop (k - 112) w]
    have hsecond : Lp ++ mu ++ w = (Lp.take 112 ++ Lp.drop 112) ++ mu ++ w := by
      conv_lhs => rw [← List.take_append_drop 112 Lp]
    have hc := congrArg₂ (· ++ ·) hfirst hsecond
    simpa only [List.append_assoc] using hc
  rw [hsplit]
  have hpre_len : (Lp ++ mu ++ w.take (k - 112)).length = n - 112 := by
    change (Lp ++ mu ++ w).length = n at hg_len
    have hgl : Lp.length + mu.length + w.length = n := by
      simpa [List.length_append, Nat.add_assoc] using hg_len
    rw [hw_len] at hgl
    have hwt : (w.take (k - 112)).length = k - 112 := by simp [hw_len]
    simp only [List.length_append, hwt]
    omega
  have hmid_len : (w.drop (k - 112) ++ Lp.take 112).length = 224 := by
    simp [hw_len]; omega
  rw [drop_take_mid (Lp ++ mu ++ w.take (k - 112)) (w.drop (k - 112) ++ Lp.take 112) _
    (n - 112) 224 (by rw [hpre_len]) (by rw [hpre_len, hmid_len])]
  rw [hpre_len, Nat.sub_self, List.drop_zero, ← hmid_len, List.take_length, hLp_take, hQ]

/-- **Regime 1 (`1 ≤ m ≤ 28`)**: If both the Seam-1 window and the Seam-2 window avoid linear
abelian `6`-powers of periods `1 ≤ m ≤ 28`, then `buildG W n s` has no cyclic abelian `6`-power of
period `1 ≤ m ≤ 28`. -/
theorem regime1_short_periods {t n s : Nat} (ht : 6 ≤ t) (hn : 280 ≤ n) (hs : s < 24)
    (hW : s + n / 2 ≤ (tauIter t [false]).length)
    (hSeam1 : AvoidsLinearAbelianSixUpTo 28
      (seam1Window ((tauIter 6 [false]).take 136) (n % 2 == 1) ((n / 2) % 2 == 1) s))
    (hSeam2 : AvoidsLinearAbelianSixUpTo 28
      (let Q := ((((tauIter t [false]).drop (n / 2 - 112)).take 136).drop s).take 112
       Q ++ revComp Q)) :
    AvoidsCyclicAbelianSixInRange 1 28 (buildG (tauIter t [false]) n s) := by
  set W := tauIter t [false]
  rw [← tauIter_take_136_eq ht] at hSeam1
  set g := buildG W n s
  have hg_len : g.length = n := buildG_length W n s (by omega) hW
  set Lp := buildGLPure W n s
  set mu := buildGMid W n s
  set w := buildGRPure W n s
  have hg_parts : g = Lp ++ mu ++ w := buildG_eq_parts W n s
  set k := n / 2
  have hk : 140 ≤ k := by omega
  have hw_len : w.length = k := by simp [w, buildGRPure]; omega
  have hLp_bounds : k - 1 ≤ Lp.length ∧ Lp.length ≤ k := by
    unfold Lp buildGLPure
    dsimp only
    split
    · simp; omega
    · split <;> (simp; omega)
  have hsum_len : Lp.length + mu.length + k = n := by
    have hl := congrArg List.length hg_parts
    rw [hg_len, List.length_append, List.length_append, hw_len] at hl
    omega
  have hw_free : ¬ HasAbelianPowerSubword 4 w := by
    intro hpow
    have hsub : IsSubword w W := isSubword_drop_take W s k hW
    exact tauIter_abelianFourFree t (hasAbelianPowerSubword_of_isSubword hsub hpow)
  have hLp_free : ¬ HasAbelianPowerSubword 4 Lp := by
    intro hpow
    have hLp_sub : IsSubword Lp (revComp w) := by
      unfold Lp buildGLPure
      dsimp only
      split
      · exact isSubword_refl _
      · split
        · exact isSubword_refl _
        · exact isSubword_take (k - 1) (by simp; omega) (isSubword_refl _)
    exact revComp_abelianFourFree hw_free (hasAbelianPowerSubword_of_isSubword hLp_sub hpow)
  intro m hm1 hm28 st hst_g hall
  have hst : st < n := by rwa [← hg_len]
  -- All 6 blocks lie inside g ++ g since st + 6 * m ≤ n - 1 + 168 < 2 * n
  have hblock_g2 : ∀ j : Nat, j < 6 →
      ((((g ++ g) ++ (g ++ g)).drop (st + j * m)).take m) =
        (((g ++ g).drop (st + j * m)).take m) := by
    intro j hj
    have hj_le : st + j * m + m ≤ 2 * g.length := by
      rw [hg_len]
      have h1 : (j + 1) * m ≤ 6 * 28 := Nat.mul_le_mul (by omega) hm28
      rw [Nat.succ_mul] at h1; omega
    simpa using drop_take_mid ([] : List Bool) (g ++ g) (g ++ g) (st + j * m) m (by simp)
      (by simp; omega)
  have hall_g2 : ∀ j : Nat, j < 6 →
      (((g ++ g).drop (st + j * m)).take m).count false =
        (((g ++ g).drop st).take m).count false := by
    intro j hj
    have h := hall j hj
    have h0 := hblock_g2 0 (by decide)
    simp only [Nat.zero_mul, Nat.add_zero] at h0
    rw [hblock_g2 j hj, h0] at h
    exact h
  -- Helper: any 4 consecutive blocks starting at st + off * m (off ≤ 2) have equal zero-counts
  have h4eq : ∀ off : Nat, off ≤ 2 → ∀ j : Nat, j < 4 →
      (((g ++ g).drop ((st + off * m) + j * m)).take m).count false =
        (((g ++ g).drop (st + off * m)).take m).count false := by
    intro off hoff j hj
    have h1 := hall_g2 (off + j) (by omega)
    have h2 := hall_g2 off (by omega)
    have hc : (st + off * m) + j * m = st + (off + j) * m := by
      rw [Nat.add_mul, Nat.add_assoc]
    rw [hc, h1, h2]
  have hnot_Lp1 : ∀ off : Nat, off ≤ 2 → ¬ ((st + off * m) + 4 * m ≤ Lp.length) := by
    intro off hoff hle
    have hg2_eq : g ++ g = ([] : List Bool) ++ Lp ++ (mu ++ w ++ g) := by
      conv_lhs => lhs; rw [hg_parts]
      simp [List.append_assoc]
    apply hLp_free
    refine four_blocks_subword_power [] Lp (mu ++ w ++ g) (st + off * m) m hm1 (by simp)
      (by simpa using hle) ?_
    intro j hj
    rw [← hg2_eq]
    exact h4eq off hoff j hj
  have hnot_w1 : ∀ off : Nat, off ≤ 2 →
      ¬ (Lp.length + mu.length ≤ st + off * m ∧ (st + off * m) + 4 * m ≤ n) := by
    intro off hoff ⟨hlo, hhi⟩
    have hg2_eq : g ++ g = (Lp ++ mu) ++ w ++ g := by
      conv_lhs => lhs; rw [hg_parts]
    apply hw_free
    refine four_blocks_subword_power (Lp ++ mu) w g (st + off * m) m hm1
      (by simp; omega) (by simp [hw_len]; omega) ?_
    intro j hj
    rw [← hg2_eq]
    exact h4eq off hoff j hj
  have hnot_Lp2 : ∀ off : Nat, off ≤ 2 →
      ¬ (n ≤ st + off * m ∧ (st + off * m) + 4 * m ≤ n + Lp.length) := by
    intro off hoff ⟨hlo, hhi⟩
    have hg2_eq : g ++ g = g ++ Lp ++ (mu ++ w) := by
      conv_lhs => rhs; rw [hg_parts]
      simp [List.append_assoc]
    apply hLp_free
    refine four_blocks_subword_power g Lp (mu ++ w) (st + off * m) m hm1
      (by simp [hg_len]; omega) (by simp [hg_len]; omega) ?_
    intro j hj
    rw [← hg2_eq]
    exact h4eq off hoff j hj
  -- Note st + 5 * m ≤ (n - 1) + 140 = n + 139 ≤ n + Lp.length!
  have h5_le : (st + 1 * m) + 4 * m ≤ n + Lp.length := by omega
  have h1_lt_n : st + m < n := by
    by_contra hge
    exact hnot_Lp2 1 (by decide) ⟨by simpa using Nat.le_of_not_lt hge, h5_le⟩
  have h5_gt_Lp : Lp.length < st + 5 * m := by
    by_contra hle
    exact hnot_Lp1 1 (by decide) (by omega)
  by_cases hCaseA : st + m < Lp.length + mu.length
  · -- Seam 1 window
    have hst_lo : Lp.length - 112 ≤ st := by
      have h0 : ¬ (st + 4 * m ≤ Lp.length) := by simpa using hnot_Lp1 0 (by decide)
      omega
    have h2_lt : st + 2 * m < Lp.length + mu.length := by
      by_contra hge
      exact hnot_w1 2 (by decide) ⟨Nat.le_of_not_lt hge, by omega⟩
    have h6_hi : st + 6 * m ≤ (Lp.length - 112) + (224 + mu.length) := by omega
    rw [← buildG_seam1_slice W n s hn hs hW] at hSeam1
    apply hSeam1 m hm1 hm28 (st - (Lp.length - 112)) (by
      have hwin_len : (((g ++ g).drop (Lp.length - 112)).take (224 + mu.length)).length =
          224 + mu.length := by
        simp [hg_len]; omega
      rw [hwin_len]; omega)
    intro j hj
    have hsub : ∀ r : Nat, r < 6 →
        (((((g ++ g).drop (Lp.length - 112)).take (224 + mu.length)).drop
          ((st - (Lp.length - 112)) + r * m)).take m) =
          (((g ++ g).drop (st + r * m)).take m) := by
      intro r hr
      have hr_le : (st - (Lp.length - 112)) + r * m + m ≤ 224 + mu.length := by
        have hmul : (r + 1) * m ≤ 6 * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.succ_mul] at hmul; omega
      rw [drop_take_drop_take (g ++ g) (Lp.length - 112) (224 + mu.length)
        ((st - (Lp.length - 112)) + r * m) m hr_le]
      congr 2; omega
    have hsj := hsub j hj
    have hs0 := hsub 0 (by decide)
    simp only [Nat.zero_mul, Nat.add_zero] at hs0
    rw [hsj, hs0]
    exact hall_g2 j hj
  · -- Seam 2 window: st + m ≥ Lp.length + mu.length, hence st + 5 * m > n
    have h5_gt_n : n < st + 5 * m := by
      by_contra hle
      exact hnot_w1 1 (by decide) ⟨by omega, by omega⟩
    have hst_ge_w : Lp.length + mu.length ≤ st := by omega
    have hst_lo : n - 112 ≤ st := by
      have h0 : ¬ (Lp.length + mu.length ≤ st ∧ st + 4 * m ≤ n) := by
        simpa using hnot_w1 0 (by decide)
      omega
    have h2_lt_n : st + 2 * m < n := by
      by_contra hge
      exact hnot_Lp2 2 (by decide) ⟨Nat.le_of_not_lt hge, by omega⟩
    have h6_hi : st + 6 * m ≤ (n - 112) + 224 := by omega
    dsimp only at hSeam2
    rw [← buildG_seam2_slice W n s hn hs hW] at hSeam2
    apply hSeam2 m hm1 hm28 (st - (n - 112)) (by
      have hwin_len : (((g ++ g).drop (n - 112)).take 224).length = 224 := by
        simp [hg_len]; omega
      rw [hwin_len]; omega)
    intro j hj
    have hsub : ∀ r : Nat, r < 6 →
        (((((g ++ g).drop (n - 112)).take 224).drop
          ((st - (n - 112)) + r * m)).take m) =
          (((g ++ g).drop (st + r * m)).take m) := by
      intro r hr
      have hr_le : (st - (n - 112)) + r * m + m ≤ 224 := by
        have hmul : (r + 1) * m ≤ 6 * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.succ_mul] at hmul; omega
      rw [drop_take_drop_take (g ++ g) (n - 112) 224
        ((st - (n - 112)) + r * m) m hr_le]
      congr 2; omega
    have hsj := hsub j hj
    have hs0 := hsub 0 (by decide)
    simp only [Nat.zero_mul, Nat.add_zero] at hs0
    rw [hsj, hs0]
    exact hall_g2 j hj

/-! ## Regime 2 (`29 ≤ m ≤ ⌊k / 2⌋`): Unconditional Impossibility -/

theorem add_mod_step {y m n : Nat} (hy : y < n) (hm : m < n) :
    (y + m) % n = if y + m < n then y + m else y + m - n := by
  by_cases hlt : y + m < n
  · simp [hlt, Nat.mod_eq_of_lt hlt]
  · simp only [hlt, ↓reduceIte]
    have hsub : y + m - n < n := by omega
    have heq : y + m = (y + m - n) + n := by omega
    conv_lhs => rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hsub]

/-- **Regime 2 (`29 ≤ m ≤ (n / 2) / 2`)**: Unconditionally impossible for all shifts `s`. -/
theorem regime2_medium_periods {t n s : Nat} (ht : 6 ≤ t) (hn : 280 ≤ n)
    (hW : s + n / 2 ≤ (tauIter t [false]).length) :
    AvoidsCyclicAbelianSixInRange 29 ((n / 2) / 2) (buildG (tauIter t [false]) n s) := by
  set W := tauIter t [false]
  set g := buildG W n s
  have hg_len : g.length = n := buildG_length W n s (by omega) hW
  have hg_pos : 0 < g.length := by omega
  set Lp := buildGLPure W n s
  set mu := buildGMid W n s
  set w := buildGRPure W n s
  have hg_parts : g = Lp ++ mu ++ w := buildG_eq_parts W n s
  set k := n / 2
  have hk : 140 ≤ k := by omega
  have hw_len : w.length = k := by simp [w, buildGRPure]; omega
  have hw_sub : IsSubword w W := isSubword_drop_take W s k hW
  have hLp_sub : IsSubword Lp (revComp w) := by
    unfold Lp buildGLPure
    dsimp only
    split
    · exact isSubword_refl _
    · split
      · exact isSubword_refl _
      · exact isSubword_take (k - 1) (by simp; omega) (isSubword_refl _)
  have hLp_bounds : k - 1 ≤ Lp.length ∧ Lp.length ≤ k := by
    unfold Lp buildGLPure
    dsimp only
    split
    · simp; omega
    · split <;> (simp; omega)
  have hmu_le : mu.length ≤ 1 := by
    unfold mu buildGMid
    dsimp only
    split
    · simp
    · split <;> simp
  have hsum_len : Lp.length + mu.length + k = n := by
    have hl := congrArg List.length hg_parts
    rw [hg_len, List.length_append, List.length_append, hw_len] at hl
    omega
  have hw_free : ¬ HasAbelianPowerSubword 4 w := by
    intro hpow
    exact tauIter_abelianFourFree t (hasAbelianPowerSubword_of_isSubword hw_sub hpow)
  have hLp_free : ¬ HasAbelianPowerSubword 4 Lp :=
    revComp_abelianFourFree hw_free ∘ hasAbelianPowerSubword_of_isSubword hLp_sub
  intro m hm29 hmk2 st hst_g hall
  have hst : st < n := by rwa [← hg_len]
  let y : Nat → Nat := fun j => (st + j * m) % n
  have hy_lt : ∀ j, y j < n := fun j => Nat.mod_lt _ (by omega)
  have hy_step : ∀ j, y (j + 1) = (y j + m) % n := by
    intro j
    dsimp [y]
    have hc : st + (j + 1) * m = (st + j * m) + m := by rw [Nat.succ_mul, Nat.add_assoc]
    rw [hc, Nat.add_mod, Nat.mod_eq_of_lt (by omega : m < n)]
  set g4 := (g ++ g) ++ (g ++ g)
  have hblk : ∀ j : Nat, j < 6 → ((g4.drop (st + j * m)).take m) = ((g ++ g).drop (y j)).take m := by
    intro j hj
    have hbound : (st + j * m) + m ≤ 4 * g.length := by
      rw [hg_len]
      have h1 : (j + 1) * m ≤ 6 * (k / 2) := Nat.mul_le_mul (by omega) hmk2
      rw [Nat.succ_mul] at h1; omega
    have hmod := g4_slice_eq_g2_mod g hg_pos (st + j * m) m (by omega) hbound
    simpa [g4, y, hg_len] using hmod
  -- All 6 blocks have equal length m and equal zero-count, hence equal delta
  have hdelta_eq : ∀ i j : Nat, i < 6 → j < 6 →
      delta (((g ++ g).drop (y i)).take m) = delta (((g ++ g).drop (y j)).take m) := by
    intro i j hi hj
    unfold delta
    have hci := hall i hi
    have hcj := hall j hj
    have hb0 := hblk 0 (by decide)
    simp only [Nat.zero_mul, Nat.add_zero] at hb0
    rw [hblk i hi, hb0] at hci
    rw [hblk j hj, hb0] at hcj
    have hli : (((g ++ g).drop (y i)).take m).length = m := by
      have := hy_lt i; simp [hg_len]; omega
    have hlj : (((g ++ g).drop (y j)).take m).length = m := by
      have := hy_lt j; simp [hg_len]; omega
    omega
  -- Pure L block => delta ≤ -1
  have hPureL_delta : ∀ j : Nat, j < 6 → y j + m ≤ Lp.length →
      delta (((g ++ g).drop (y j)).take m) ≤ -1 := by
    intro j _ hle
    have hg2 : g ++ g = ([] : List Bool) ++ Lp ++ (mu ++ w ++ g) := by
      conv_lhs => lhs; rw [hg_parts]
      simp [List.append_assoc]
    have hsl : (((g ++ g).drop (y j)).take m) = (Lp.drop (y j)).take m := by
      rw [hg2, drop_take_mid [] Lp _ (y j) m (by simp) (by simpa using hle)]
      simp
    rw [hsl]
    have hsub1 : IsSubword ((Lp.drop (y j)).take m) (revComp w) :=
      (isSubword_drop_take Lp (y j) m hle).trans hLp_sub
    exact revComp_factor_delta_le_neg_one (by omega) hw_sub hsub1 (by simp; omega)
  -- Pure R block => delta ≥ +1
  have hPureR_delta : ∀ j : Nat, j < 6 → Lp.length + mu.length ≤ y j → y j + m ≤ n →
      1 ≤ delta (((g ++ g).drop (y j)).take m) := by
    intro j _ hlo hhi
    have hg2 : g ++ g = (Lp ++ mu) ++ w ++ g := by
      conv_lhs => lhs; rw [hg_parts]
    have hsl : (((g ++ g).drop (y j)).take m) =
        (w.drop (y j - (Lp.length + mu.length))).take m := by
      rw [hg2, drop_take_mid (Lp ++ mu) w g (y j) m (by simp; omega)
        (by simp [hw_len]; omega)]
      simp
    rw [hsl]
    have hsub1 : IsSubword ((w.drop (y j - (Lp.length + mu.length))).take m) W :=
      (isSubword_drop_take w (y j - (Lp.length + mu.length)) m (by omega)).trans hw_sub
    exact tauIter_factor_delta_ge_one (by omega) hsub1 (by simp [hw_len]; omega)
  -- No interior block j ∈ {1, 2, 3, 4} can straddle Seam 1 or Seam 2
  have hNoStraddle : ∀ j : Nat, 1 ≤ j → j ≤ 4 →
      (y j + m ≤ Lp.length) ∨ (Lp.length + mu.length ≤ y j ∧ y j + m ≤ n) := by
    intro j hj1 hj4
    have hyj_lt := hy_lt j
    by_cases h1 : y j + m ≤ Lp.length
    · exact Or.inl h1
    · by_cases h2 : Lp.length + mu.length ≤ y j ∧ y j + m ≤ n
      · exact Or.inr h2
      · exfalso
        by_cases hS1 : y j < Lp.length + mu.length
        · -- Straddles Seam 1: Lp.length < y j + m and y j < Lp.length + mu.length
          have hgt : Lp.length < y j + m := by omega
          have hy_ge_m : m ≤ y j := by omega
          have hyjm1 : y (j - 1) < n := hy_lt (j - 1)
          -- Previous block j - 1 has y (j - 1) = y j - m (PureL)
          have hprev_eq : y (j - 1) = y j - m := by
            have hs1 := hy_step (j - 1)
            have hj_eq : j - 1 + 1 = j := by omega
            rw [hj_eq, add_mod_step hyjm1 (by omega)] at hs1
            split at hs1 <;> omega
          -- Next block j + 1 has y (j + 1) = y j + m (PureR)
          have hnext_eq : y (j + 1) = y j + m := by
            rw [hy_step j, add_mod_step hyj_lt (by omega)]
            split <;> omega
          have hdL := hPureL_delta (j - 1) (by omega) (by omega)
          have hdR := hPureR_delta (j + 1) (by omega) (by omega) (by omega)
          have heq := hdelta_eq (j - 1) (j + 1) (by omega) (by omega)
          omega
        · -- Straddles Seam 2: Lp.length + mu.length ≤ y j < n < y j + m
          have hgt_n : n < y j + m := by omega
          have hy_ge_m : m ≤ y j := by omega
          have hyjm1 : y (j - 1) < n := hy_lt (j - 1)
          have hprev_eq : y (j - 1) = y j - m := by
            have hs1 := hy_step (j - 1)
            have hj_eq : j - 1 + 1 = j := by omega
            rw [hj_eq, add_mod_step hyjm1 (by omega)] at hs1
            split at hs1 <;> omega
          have hnext_eq : y (j + 1) = y j + m - n := by
            rw [hy_step j, add_mod_step hyj_lt (by omega)]
            split <;> omega
          have hdR := hPureR_delta (j - 1) (by omega) (by omega) (by omega)
          have hdL := hPureL_delta (j + 1) (by omega) (by omega)
          have heq := hdelta_eq (j - 1) (j + 1) (by omega) (by omega)
          omega
  -- Now all j ∈ {1, 2, 3, 4} are PureL or PureR, and cannot mix PureL with PureR
  rcases hNoStraddle 1 (by decide) (by decide) with h1L | h1R
  · -- All of 1, 2, 3, 4 must be PureL
    have hallL : ∀ j : Nat, 1 ≤ j → j ≤ 4 → y j + m ≤ Lp.length := by
      intro j hj1 hj4
      rcases hNoStraddle j hj1 hj4 with hL | ⟨hR1, hR2⟩
      · exact hL
      · exfalso
        have hd1 := hPureL_delta 1 (by decide) h1L
        have hdj := hPureR_delta j (by omega) hR1 hR2
        have heq := hdelta_eq 1 j (by decide) (by omega)
        omega
    have hy2 : y 2 = y 1 + m := by
      have := hallL 1 (by decide) (by decide)
      rw [hy_step 1, Nat.mod_eq_of_lt (by omega)]
    have hy3 : y 3 = y 1 + 2 * m := by
      have := hallL 2 (by decide) (by decide)
      rw [hy_step 2, Nat.mod_eq_of_lt (by omega), hy2]; omega
    have hy4 : y 4 = y 1 + 3 * m := by
      have := hallL 3 (by decide) (by decide)
      rw [hy_step 3, Nat.mod_eq_of_lt (by omega), hy3]; omega
    have h4_bound : y 1 + 4 * m ≤ Lp.length := by
      have := hallL 4 (by decide) (by decide)
      omega
    apply hLp_free
    have hg2 : g ++ g = ([] : List Bool) ++ Lp ++ (mu ++ w ++ g) := by
      conv_lhs => lhs; rw [hg_parts]
      simp [List.append_assoc]
    refine four_blocks_subword_power [] Lp (mu ++ w ++ g) (y 1) m (by omega) (by simp)
      (by simpa using h4_bound) ?_
    intro r hr
    rw [← hg2]
    have h1r : y (1 + r) = y 1 + r * m := by
      match r, hr with
      | 0, _ => simp
      | 1, _ => simpa using hy2
      | 2, _ => simpa using hy3
      | 3, _ => simpa using hy4
    rw [← h1r, ← hblk (1 + r) (by omega), ← hblk 1 (by decide)]
    exact (hall (1 + r) (by omega)).trans (hall 1 (by decide)).symm
  · -- All of 1, 2, 3, 4 must be PureR
    have hallR : ∀ j : Nat, 1 ≤ j → j ≤ 4 → Lp.length + mu.length ≤ y j ∧ y j + m ≤ n := by
      intro j hj1 hj4
      rcases hNoStraddle j hj1 hj4 with hL | hR
      · exfalso
        have hd1 := hPureR_delta 1 (by decide) h1R.1 h1R.2
        have hdj := hPureL_delta j (by omega) hL
        have heq := hdelta_eq 1 j (by decide) (by omega)
        omega
      · exact hR
    have hlt_n : ∀ j : Nat, 1 ≤ j → j ≤ 3 → y j + m < n := by
      intro j hj1 hj3
      have hjR := hallR j hj1 (by omega)
      have hnextR := hallR (j + 1) (by omega) (by omega)
      by_contra hge
      have heq_n : y j + m = n := by omega
      have h0 : y (j + 1) = 0 := by rw [hy_step j, heq_n, Nat.mod_self]
      rw [h0] at hnextR
      omega
    have hy2 : y 2 = y 1 + m := by
      rw [hy_step 1, Nat.mod_eq_of_lt (hlt_n 1 (by decide) (by decide))]
    have hy3 : y 3 = y 1 + 2 * m := by
      rw [hy_step 2, Nat.mod_eq_of_lt (hlt_n 2 (by decide) (by decide)), hy2]; omega
    have hy4 : y 4 = y 1 + 3 * m := by
      rw [hy_step 3, Nat.mod_eq_of_lt (hlt_n 3 (by decide) (by decide)), hy3]; omega
    have h4_bound : y 1 + 4 * m ≤ n := by
      have := (hallR 4 (by decide) (by decide)).2
      omega
    apply hw_free
    have hg2 : g ++ g = (Lp ++ mu) ++ w ++ g := by
      conv_lhs => lhs; rw [hg_parts]
    refine four_blocks_subword_power (Lp ++ mu) w g (y 1) m (by omega)
      (by have := h1R.1; simp; omega) (by simp [hw_len]; omega) ?_
    intro r hr
    rw [← hg2]
    have h1r : y (1 + r) = y 1 + r * m := by
      match r, hr with
      | 0, _ => simp
      | 1, _ => simpa using hy2
      | 2, _ => simpa using hy3
      | 3, _ => simpa using hy4
    rw [← h1r, ← hblk (1 + r) (by omega), ← hblk 1 (by decide)]
    exact (hall (1 + r) (by omega)).trans (hall 1 (by decide)).symm

end TruthMines.Results.CyclicAbelianPowers
