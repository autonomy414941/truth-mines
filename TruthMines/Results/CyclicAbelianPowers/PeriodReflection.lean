module

public import TruthMines.Results.CyclicAbelianPowers.Defs

/-!
# Period Reflection (Peltomäki–Whiteland Lemma 2.7) and Linear-Pass Sliding-Window Checker

Proves the period-reflection lemma (Lemma 2.7 of Peltomäki and Whiteland, 2020): if `w^ω` contains
an abelian `N`-power of period `m` with `1 ≤ m < |w|`, then `w^ω` also contains an abelian `N`-power
of complementary period `|w| - m`. Consequently, cyclic avoidance of abelian `N`-powers is decided by
periods `1 ≤ m ≤ ⌊|w| / 2⌋` and starting offsets `0 ≤ start < |w|`.

Provides a pure-kernel-friendly linear sliding-window decision procedure `checkCyclicAvoidsBool`
over binary words (`List Bool`), proves its soundness and completeness for
`AvoidsAbelianPowersCyclically`, and certifies the `n = 8` binary lower-bound obstruction
(`¬ ∃ w, |w| = 8 ∧ AvoidsAbelianPowersCyclically 4 w`, hence `𝒜(2) ≥ 5`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CyclicAbelianPowers

/-- Canonical conversion `Bool → Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToFin2 : Bool → Fin 2
  | false => ⟨0, by decide⟩
  | true => ⟨1, by decide⟩

/-- Canonical conversion `Fin 2 → Bool` (`0 ↦ false`, `1 ↦ true`). -/
def fin2ToBool (x : Fin 2) : Bool :=
  x.val == 1

@[simp]
theorem fin2ToBool_boolToFin2 (b : Bool) : fin2ToBool (boolToFin2 b) = b := by
  cases b <;> rfl

@[simp]
theorem boolToFin2_fin2ToBool (x : Fin 2) : boolToFin2 (fin2ToBool x) = x := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => rfl
  | 1, _ => rfl

theorem map_boolToFin2_fin2ToBool (v : List (Fin 2)) :
    (v.map fin2ToBool).map boolToFin2 = v := by
  induction v with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl

theorem fin2_count_zero_add_count_one :
    ∀ u : List (Fin 2), u.count 0 + u.count 1 = u.length
  | [] => rfl
  | x :: xs => by
      have ih := fin2_count_zero_add_count_one xs
      rcases fin2_eq_zero_or_one x with rfl | rfl
      · have h0 : ((0 : Fin 2) :: xs).count 0 = xs.count 0 + 1 := List.count_cons_self
        have h1 : ((0 : Fin 2) :: xs).count 1 = xs.count 1 :=
          List.count_cons_of_ne (by decide)
        rw [h0, h1, List.length_cons]
        omega
      · have h0 : ((1 : Fin 2) :: xs).count 0 = xs.count 0 :=
          List.count_cons_of_ne (by decide)
        have h1 : ((1 : Fin 2) :: xs).count 1 = xs.count 1 + 1 := List.count_cons_self
        rw [h0, h1, List.length_cons]
        omega

theorem abelianEquiv_fin2_iff_count_zero {u v : List (Fin 2)} (hlen : u.length = v.length) :
    AbelianEquiv u v ↔ u.count 0 = v.count 0 := by
  constructor
  · intro h
    exact h 0
  · intro h0 a
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · exact h0
    · have hu := fin2_count_zero_add_count_one u
      have hv := fin2_count_zero_add_count_one v
      omega

@[simp]
theorem count_zero_map_boolToFin2 :
    ∀ u : List Bool, (u.map boolToFin2).count 0 = u.count false
  | [] => rfl
  | false :: xs => by
      simp only [List.map_cons, boolToFin2]
      change ((0 : Fin 2) :: xs.map boolToFin2).count 0 = (false :: xs).count false
      rw [List.count_cons_self, List.count_cons_self, count_zero_map_boolToFin2 xs]
  | true :: xs => by
      simp only [List.map_cons, boolToFin2]
      change ((1 : Fin 2) :: xs.map boolToFin2).count 0 = (true :: xs).count false
      rw [List.count_cons_of_ne (by decide), List.count_cons_of_ne (by decide),
        count_zero_map_boolToFin2 xs]

/-- Blockwise slice characterization of an abelian `N`-power of period `m` occurring in `w^ω`. -/
def ExistsPeriodicAbelianPower {k : Nat} (w : List (Fin k)) (hw : 0 < w.length)
    (N m : Nat) : Prop :=
  2 ≤ N ∧ 1 ≤ m ∧
  ∃ start : Nat, ∀ j : Nat, j < N →
    AbelianEquiv
      (sliceInfinite (periodicWord w hw) (start + j * m) m)
      (sliceInfinite (periodicWord w hw) start m)

theorem sliceInfinite_blocks_flatten {α : Type} (W : Nat → α) (m : Nat) :
    ∀ (n start : Nat),
      sliceInfinite W start (n * m) =
        ((List.range n).map (fun j => sliceInfinite W (start + j * m) m)).flatten
  | 0, start => by simp [sliceInfinite]
  | n + 1, start => by
      have hmul : (n + 1) * m = n * m + m := Nat.succ_mul n m
      rw [hmul, sliceInfinite_add, sliceInfinite_blocks_flatten W m n start,
        List.range_succ, List.map_append, List.flatten_append]
      simp

theorem flatten_eq_sliceInfinite_blocks {α : Type} (W : Nat → α) (m : Nat) :
    ∀ (blocks : List (List α)) (start : Nat),
      (∀ b ∈ blocks, b.length = m) →
      sliceInfinite W start blocks.flatten.length = blocks.flatten →
      ∀ (j : Nat) (hj : j < blocks.length),
        blocks[j]'hj = sliceInfinite W (start + j * m) m
  | [], _, _, _, _, hj => nomatch hj
  | b :: bs, start, hblen, hslice, j, hj => by
      have hb : b.length = m := hblen b (by simp)
      have htot : (b :: bs).flatten.length = m + bs.flatten.length := by
        simp [hb]
      rw [htot, sliceInfinite_add] at hslice
      simp only [List.flatten_cons] at hslice
      have hinj := List.append_inj hslice (by rw [length_sliceInfinite, hb])
      cases j with
      | zero =>
          simpa using hinj.left.symm
      | succ j' =>
          have hj' : j' < bs.length := Nat.lt_of_succ_lt_succ hj
          have hsub := flatten_eq_sliceInfinite_blocks W m bs (start + m)
            (fun x hx => hblen x (List.mem_cons_of_mem b hx)) hinj.right j' hj'
          have hidx : (b :: bs)[j' + 1]'hj = bs[j']'hj' := rfl
          rw [hidx, hsub]
          congr 1
          rw [Nat.succ_mul]
          omega

theorem exists_abelianPower_iff_periodic {k : Nat} (w : List (Fin k)) (hw : 0 < w.length)
    (N m : Nat) :
    (∃ u : List (Fin k), IsAbelianPower N m u ∧ OccursInInfinite u (periodicWord w hw)) ↔
      ExistsPeriodicAbelianPower w hw N m := by
  constructor
  · rintro ⟨u, ⟨hN, hm, blocks, hlen, rfl, hblen, hbeq⟩, ⟨start, hslice⟩⟩
    refine ⟨hN, hm, start, fun j hj => ?_⟩
    have hj' : j < blocks.length := by simpa [hlen] using hj
    have h0' : 0 < blocks.length := by omega
    have hbj := flatten_eq_sliceInfinite_blocks (periodicWord w hw) m blocks start hblen hslice j hj'
    have hb0 := flatten_eq_sliceInfinite_blocks (periodicWord w hw) m blocks start hblen hslice 0 h0'
    simp only [Nat.zero_mul, Nat.add_zero] at hb0
    rw [← hbj, ← hb0]
    exact hbeq (blocks[j]'hj') (List.getElem_mem hj') (blocks[0]'h0') (List.getElem_mem h0')
  · rintro ⟨hN, hm, start, heq⟩
    let blocks := (List.range N).map (fun j => sliceInfinite (periodicWord w hw) (start + j * m) m)
    refine ⟨blocks.flatten, ⟨hN, hm, blocks, by simp [blocks], rfl, ?_, ?_⟩, ⟨start, ?_⟩⟩
    · intro b hb
      rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
      exact length_sliceInfinite _ _ _
    · intro b₁ hb₁ b₂ hb₂
      rcases List.mem_map.mp hb₁ with ⟨j₁, hj₁, rfl⟩
      rcases List.mem_map.mp hb₂ with ⟨j₂, hj₂, rfl⟩
      have hj₁' : j₁ < N := List.mem_range.mp hj₁
      have hj₂' : j₂ < N := List.mem_range.mp hj₂
      exact (heq j₁ hj₁').trans (heq j₂ hj₂').symm
    · have hflen : blocks.flatten.length = N * m := by
        have h1 : blocks.map List.length = List.replicate N m := by
          apply List.ext_getElem
          · simp [blocks]
          · intro i hi1 hi2
            simp [blocks]
        rw [List.length_flatten, h1, List.sum_replicate, Nat.nsmul_eq_mul]
      rw [hflen]
      exact sliceInfinite_blocks_flatten (periodicWord w hw) m N start

theorem periodicWord_add_period {k : Nat} (w : List (Fin k)) (hw : 0 < w.length) (i : Nat) :
    periodicWord w hw (i + w.length) = periodicWord w hw i := by
  simp [periodicWord, Nat.add_mod_right]

theorem periodicWord_add_mul_period {k : Nat} (w : List (Fin k)) (hw : 0 < w.length)
    (i r : Nat) :
    periodicWord w hw (i + r * w.length) = periodicWord w hw i := by
  induction r with
  | zero => simp
  | succ r ih =>
      have h : i + (r + 1) * w.length = (i + r * w.length) + w.length := by
        rw [Nat.succ_mul, Nat.add_assoc]
      rw [h, periodicWord_add_period, ih]

theorem sliceInfinite_periodic_shift {k : Nat} (w : List (Fin k)) (hw : 0 < w.length)
    (s r len : Nat) :
    sliceInfinite (periodicWord w hw) (s + r * w.length) len =
      sliceInfinite (periodicWord w hw) s len := by
  simp only [sliceInfinite]
  apply List.map_congr_left
  intro j _
  have h : s + r * w.length + j = (s + j) + r * w.length := by omega
  rw [h, periodicWord_add_mul_period]

theorem sliceInfinite_count_full_period {k : Nat} (w : List (Fin k)) (hw : 0 < w.length)
    (a : Fin k) :
    ∀ s : Nat,
      (sliceInfinite (periodicWord w hw) s w.length).count a =
        (sliceInfinite (periodicWord w hw) 0 w.length).count a
  | 0 => rfl
  | s + 1 => by
      have h1 : sliceInfinite (periodicWord w hw) s (1 + w.length) =
          sliceInfinite (periodicWord w hw) s 1 ++
            sliceInfinite (periodicWord w hw) (s + 1) w.length :=
        sliceInfinite_add _ s 1 w.length
      have h2 : sliceInfinite (periodicWord w hw) s (w.length + 1) =
          sliceInfinite (periodicWord w hw) s w.length ++
            sliceInfinite (periodicWord w hw) (s + w.length) 1 :=
        sliceInfinite_add _ s w.length 1
      have h3 : sliceInfinite (periodicWord w hw) (s + w.length) 1 =
          sliceInfinite (periodicWord w hw) s 1 := by
        simpa using sliceInfinite_periodic_shift w hw s 1 1
      have h12 : 1 + w.length = w.length + 1 := Nat.add_comm 1 w.length
      rw [h12] at h1
      have heq : sliceInfinite (periodicWord w hw) s 1 ++
            sliceInfinite (periodicWord w hw) (s + 1) w.length =
          sliceInfinite (periodicWord w hw) s w.length ++
            sliceInfinite (periodicWord w hw) s 1 := by
        rw [← h1, h2, h3]
      have hcnt := congrArg (fun l => l.count a) heq
      simp only [List.count_append] at hcnt
      have ih := sliceInfinite_count_full_period w hw a s
      omega

/-- **Lemma 2.7 (Peltomäki–Whiteland Period Reflection)**:
If `w^ω` contains an abelian `N`-power of period `m` with `1 ≤ m < |w|`, then `w^ω` also contains
an abelian `N`-power of period `|w| - m`. -/
theorem period_reflection {k : Nat} (w : List (Fin k)) (hw : 0 < w.length) {N m : Nat}
    (hm_lt : m < w.length) (h : ExistsPeriodicAbelianPower w hw N m) :
    ExistsPeriodicAbelianPower w hw N (w.length - m) := by
  rcases h with ⟨hN, hm, start, heq⟩
  have hm' : 1 ≤ w.length - m := by omega
  refine ⟨hN, hm', start + N * m, fun r hr => ?_⟩
  intro a
  have key : ∀ t : Nat, t < N →
      (sliceInfinite (periodicWord w hw) ((start + N * m) + t * (w.length - m)) (w.length - m)).count a +
        (sliceInfinite (periodicWord w hw) start m).count a =
      (sliceInfinite (periodicWord w hw) 0 w.length).count a := by
    intro t ht
    let j := N - 1 - t
    have hj : j < N := by omega
    have hpos : (start + N * m) + t * (w.length - m) = (start + t * w.length + j * m) + m := by
      dsimp [j]
      have h2 : m ≤ w.length := by omega
      have hN1 : (N - 1 - t) + t + 1 = N := by omega
      calc
        start + N * m + t * (w.length - m)
            = start + ((N - 1 - t) + t + 1) * m + t * (w.length - m) := by rw [hN1]
        _ = start + (N - 1 - t) * m + t * m + m + t * (w.length - m) := by
              simp [Nat.add_mul, Nat.add_assoc]
        _ = start + (t * m + t * (w.length - m)) + (N - 1 - t) * m + m := by omega
        _ = start + t * w.length + (N - 1 - t) * m + m := by
              rw [← Nat.mul_add, Nat.add_sub_of_le h2]
    have hsum : m + (w.length - m) = w.length := by omega
    have hfull :
        (sliceInfinite (periodicWord w hw) (start + t * w.length + j * m) (m + (w.length - m))).count a =
          (sliceInfinite (periodicWord w hw) 0 w.length).count a := by
      rw [hsum]
      exact sliceInfinite_count_full_period w hw a (start + t * w.length + j * m)
    rw [sliceInfinite_add, List.count_append, ← hpos] at hfull
    have hshift : sliceInfinite (periodicWord w hw) (start + t * w.length + j * m) m =
        sliceInfinite (periodicWord w hw) (start + j * m) m := by
      have hc : start + t * w.length + j * m = (start + j * m) + t * w.length := by omega
      rw [hc]
      exact sliceInfinite_periodic_shift w hw (start + j * m) t m
    rw [hshift, heq j hj a] at hfull
    omega
  have kr := key r hr
  have k0 := key 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at k0
  omega

/-- Restricting to periods `1 ≤ m ≤ |w| / 2` and starts `0 ≤ start < |w|` characterizes cyclic
avoidance of abelian `N`-powers. -/
theorem avoidsAbelianPowersCyclically_iff_half_period {k : Nat} (N : Nat) (hN : 2 ≤ N)
    (w : List (Fin k)) (hw : 0 < w.length) :
    AvoidsAbelianPowersCyclically N w ↔
      ∀ m : Nat, 1 ≤ m → m ≤ w.length / 2 →
        ∀ start : Nat, start < w.length →
          ¬ ∀ j : Nat, j < N →
              AbelianEquiv
                (sliceInfinite (periodicWord w hw) (start + j * m) m)
                (sliceInfinite (periodicWord w hw) start m) := by
  constructor
  · intro hAv m hm1 hm2 start _ hall
    rcases hAv with ⟨_, hAvoid⟩
    have hPer : ExistsPeriodicAbelianPower w hw N m := ⟨hN, hm1, start, hall⟩
    rcases (exists_abelianPower_iff_periodic w hw N m).mpr hPer with ⟨u, hPow, hOcc⟩
    have hge := hAvoid u m hPow hOcc
    omega
  · intro hHalf
    refine ⟨hw, fun u m hPow hOcc => ?_⟩
    by_contra hlt
    have hm_lt : m < w.length := Nat.lt_of_not_ge hlt
    have hPer : ExistsPeriodicAbelianPower w hw N m :=
      (exists_abelianPower_iff_periodic w hw N m).mp ⟨u, hPow, hOcc⟩
    have hPerHalf : ∃ m₀ : Nat, 1 ≤ m₀ ∧ m₀ ≤ w.length / 2 ∧
        ExistsPeriodicAbelianPower w hw N m₀ := by
      by_cases hle : m ≤ w.length / 2
      · exact ⟨m, hPow.2.1, hle, hPer⟩
      · refine ⟨w.length - m, by omega, by omega, period_reflection w hw hm_lt hPer⟩
    rcases hPerHalf with ⟨m₀, hm₀1, hm₀2, ⟨_, _, start, hall⟩⟩
    let r := start / w.length
    let st₀ := start % w.length
    have hst₀_lt : st₀ < w.length := Nat.mod_lt start hw
    have hstart_eq : start = st₀ + r * w.length := by
      dsimp [st₀, r]
      have hdiv := Nat.mod_add_div start w.length
      rw [Nat.mul_comm] at hdiv
      omega
    apply hHalf m₀ hm₀1 hm₀2 st₀ hst₀_lt
    intro j hj
    have hj_eq := hall j hj
    have hs1 : sliceInfinite (periodicWord w hw) (start + j * m₀) m₀ =
        sliceInfinite (periodicWord w hw) (st₀ + j * m₀) m₀ := by
      have hc : start + j * m₀ = (st₀ + j * m₀) + r * w.length := by omega
      rw [hc]
      exact sliceInfinite_periodic_shift w hw (st₀ + j * m₀) r m₀
    have hs0 : sliceInfinite (periodicWord w hw) start m₀ =
        sliceInfinite (periodicWord w hw) st₀ m₀ := by
      rw [hstart_eq]
      exact sliceInfinite_periodic_shift w hw st₀ r m₀
    rw [← hs1, ← hs0]
    exact hj_eq

/-! ## Pure-Kernel Linear Sliding-Window Checker over `List Bool` -/

/-- Two-pointer sliding-window zero-count stepper. -/
def slideCounts (cur : Nat) : List Bool → List Bool → List Nat
  | _, [] => [cur]
  | [], _ :: _ => [cur]
  | bOut :: restOut, bIn :: restIn =>
      let next := cur + (if bIn then 0 else 1) - (if bOut then 0 else 1)
      cur :: slideCounts next restOut restIn

/-- `winCounts m xs` returns the list of `false`-counts of all contiguous windows of length `m`
in `xs` (empty if `xs.length < m`). Runs in `O(|xs|)` steps in the pure kernel. -/
def winCounts (m : Nat) (xs : List Bool) : List Nat :=
  if xs.length < m then []
  else slideCounts ((xs.take m).count false) xs (xs.drop m)

/-- Folds `steps` passes of `zipWith (&&) acc (acc.drop m)` to detect `steps + 1` consecutive
period-`m` equalities. -/
def andShiftIter : Nat → Nat → List Bool → List Bool
  | 0, _, eb => eb
  | k + 1, m, eb => andShiftIter k m (List.zipWith (· && ·) eb (eb.drop m))

/-- Checks whether any starting index `start < limit` in `xs` begins an abelian `N`-power of
period `m` (assuming `xs.length ≥ limit + N * m - 1` and `N ≥ 2`). -/
def hasAbelianPowerAtPeriod (N m limit : Nat) (xs : List Bool) : Bool :=
  let wc := winCounts m xs
  let eq1 := List.zipWith (· == ·) wc (wc.drop m)
  let eqAll := andShiftIter (N - 2) m eq1
  (eqAll.take limit).any id

/-- Minimal finite prefix of `w^ω` of length `≥ targetLen` constructed by repeating `w`. -/
def repeatToLength (w : List Bool) (targetLen : Nat) : List Bool :=
  if w.isEmpty then []
  else
    let reps := targetLen / w.length + 2
    ((List.replicate reps w).flatten).take targetLen

/-- Pure-kernel linear-pass `Bool` checker for cyclic abelian `N`-power avoidance on `w`. -/
def checkCyclicAvoidsBool (N : Nat) (w : List Bool) : Bool :=
  let n := w.length
  if n ≤ 1 then
    n == 1
  else
    let half := n / 2
    let ww := repeatToLength w (n + N * half)
    (List.range half).all fun mIdx =>
      !(hasAbelianPowerAtPeriod N (mIdx + 1) n ww)

theorem count_false_cons (b : Bool) (xs : List Bool) :
    (b :: xs).count false = xs.count false + (if b then 0 else 1) := by
  cases b
  · simp [List.count_cons_self]
  · rw [List.count_cons_of_ne (by decide)]
    simp

theorem count_false_append_single (xs : List Bool) (b : Bool) :
    (xs ++ [b]).count false = xs.count false + (if b then 0 else 1) := by
  rw [List.count_append]
  cases b <;> simp

theorem take_succ_eq_append_getElem {α : Type} :
    ∀ (xs : List α) (m : Nat) (hm : m < xs.length),
      xs.take (m + 1) = xs.take m ++ [xs[m]'hm]
  | [], _, hm => nomatch hm
  | x :: xs, 0, _ => by simp
  | x :: xs, m + 1, hm => by
      simp only [List.take_succ_cons, List.cons_append]
      congr 1
      exact take_succ_eq_append_getElem xs m (Nat.lt_of_succ_lt_succ hm)

theorem drop_eq_getElem_cons {α : Type} :
    ∀ (xs : List α) (m : Nat) (hm : m < xs.length),
      xs.drop m = (xs[m]'hm) :: xs.drop (m + 1)
  | [], _, hm => nomatch hm
  | x :: xs, 0, _ => by simp
  | x :: xs, m + 1, hm => by
      simp only [List.drop_succ_cons]
      exact drop_eq_getElem_cons xs m (Nat.lt_of_succ_lt_succ hm)

theorem slideCounts_spec (m : Nat) :
    ∀ (tail : List Bool) (xs : List Bool),
      xs.drop m = tail →
      m ≤ xs.length →
      slideCounts ((xs.take m).count false) xs tail =
        (List.range (xs.length + 1 - m)).map (fun i => ((xs.drop i).take m).count false)
  | [], xs, hdrop, hle => by
      have hlen : xs.length = m := by
        have hd : (xs.drop m).length = 0 := by rw [hdrop]; rfl
        simp at hd; omega
      have hr : xs.length + 1 - m = 1 := by omega
      rw [hr]
      cases xs <;> simp [slideCounts]
  | bIn :: restIn, [], hdrop, _ => by
      simp at hdrop
  | bIn :: restIn, bOut :: xs', hdrop, hle => by
      have hlt : m < (bOut :: xs').length := by
        by_contra hge
        have hnil : (bOut :: xs').drop m = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop] at hnil
        cases hnil
      have hhead : (bOut :: xs')[m]'hlt = bIn ∧ (bOut :: xs').drop (m + 1) = restIn := by
        have hd := drop_eq_getElem_cons (bOut :: xs') m hlt
        rw [hdrop] at hd
        exact List.cons.inj hd.symm
      rcases hhead with ⟨hbIn, hrestIn⟩
      have hstep : ((bOut :: xs').take m).count false + (if bIn then 0 else 1) -
          (if bOut then 0 else 1) = (xs'.take m).count false := by
        have ht1 := take_succ_eq_append_getElem (bOut :: xs') m hlt
        rw [hbIn] at ht1
        have hc1 : (((bOut :: xs').take (m + 1)).count false) =
            ((bOut :: xs').take m).count false + (if bIn then 0 else 1) := by
          rw [ht1, count_false_append_single]
        have hc2 : (((bOut :: xs').take (m + 1)).count false) =
            (xs'.take m).count false + (if bOut then 0 else 1) := by
          simp only [List.take_succ_cons, count_false_cons]
        omega
      simp only [slideCounts]
      rw [hstep]
      have hdrop' : xs'.drop m = restIn := by
        simpa [List.drop_succ_cons] using hrestIn
      have hle' : m ≤ xs'.length := by simp at hlt; omega
      rw [slideCounts_spec m restIn xs' hdrop' hle']
      have hr : (bOut :: xs').length + 1 - m = 1 + (xs'.length + 1 - m) := by
        simp; omega
      rw [hr, List.range_add, List.map_append]
      simp only [List.range_one, List.map_cons, List.map_nil, List.drop_zero, List.cons_append,
        List.nil_append, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a _
      simp [Function.comp, Nat.add_comm 1 a]

theorem winCounts_eq_map (m : Nat) (xs : List Bool) (hle : m ≤ xs.length) :
    winCounts m xs =
      (List.range (xs.length + 1 - m)).map (fun i => ((xs.drop i).take m).count false) := by
  unfold winCounts
  have hnot : ¬ xs.length < m := by omega
  simp only [hnot, ↓reduceIte]
  exact slideCounts_spec m (xs.drop m) xs rfl hle

theorem zipWith_and_spec (m : Nat) (eb : List Bool) (P : Nat → Prop)
    (hlen : ∀ i, i < eb.length → (eb[i]? = some true ↔ P i)) :
    ∀ i, i < eb.length - m →
      ((List.zipWith (· && ·) eb (eb.drop m))[i]? = some true ↔ P i ∧ P (i + m)) := by
  intro i hi
  have hzlen : (List.zipWith (· && ·) eb (eb.drop m)).length = eb.length - m := by
    simp
  have hi_eb : i < eb.length := by omega
  have him_eb : i + m < eb.length := by omega
  have hi_drop : i < (eb.drop m).length := by simp; omega
  have hget : (List.zipWith (· && ·) eb (eb.drop m))[i]? =
      some (eb[i]'hi_eb && (eb.drop m)[i]'hi_drop) := by
    rw [List.getElem?_eq_getElem (by omega), List.getElem_zipWith]
  rw [hget, Option.some.injEq, Bool.and_eq_true]
  have hd : (eb.drop m)[i]'hi_drop = eb[i + m]'him_eb := by
    rw [List.getElem_drop]; congr 1; omega
  rw [hd]
  have h1 := hlen i hi_eb
  rw [List.getElem?_eq_getElem hi_eb, Option.some.injEq] at h1
  have h2 := hlen (i + m) him_eb
  rw [List.getElem?_eq_getElem him_eb, Option.some.injEq] at h2
  exact ⟨fun ⟨a, b⟩ => ⟨h1.mp a, h2.mp b⟩, fun ⟨a, b⟩ => ⟨h1.mpr a, h2.mpr b⟩⟩

theorem andShiftIter_length :
    ∀ (steps m : Nat) (eb : List Bool),
      (andShiftIter steps m eb).length = eb.length - steps * m
  | 0, _, eb => by simp [andShiftIter]
  | k + 1, m, eb => by
      simp only [andShiftIter]
      rw [andShiftIter_length k m]
      have hz : (List.zipWith (· && ·) eb (eb.drop m)).length = eb.length - m := by
        simp
      rw [hz]
      have hmul : (k + 1) * m = m + k * m := by rw [Nat.succ_mul, Nat.add_comm]
      omega

theorem andShiftIter_spec :
    ∀ (steps m : Nat) (eb : List Bool) (P : Nat → Prop),
      (∀ i, i < eb.length → (eb[i]? = some true ↔ P i)) →
      ∀ i, i < eb.length - steps * m →
        ((andShiftIter steps m eb)[i]? = some true ↔ ∀ j, j ≤ steps → P (i + j * m))
  | 0, m, eb, P, hP, i, hi => by
      simp only [andShiftIter, Nat.zero_mul, Nat.sub_zero] at hi ⊢
      rw [hP i hi]
      constructor
      · intro h j hj
        have hj0 : j = 0 := by omega
        subst hj0; simpa using h
      · intro h
        simpa using h 0 (Nat.le_refl 0)
  | k + 1, m, eb, P, hP, i, hi => by
      simp only [andShiftIter]
      let eb' := List.zipWith (· && ·) eb (eb.drop m)
      have heb'_len : eb'.length = eb.length - m := by simp [eb']
      have hP' : ∀ idx, idx < eb'.length → (eb'[idx]? = some true ↔ P idx ∧ P (idx + m)) := by
        intro idx hidx
        rw [heb'_len] at hidx
        exact zipWith_and_spec m eb P hP idx hidx
      have hi' : i < eb'.length - k * m := by
        rw [heb'_len]
        have hmul : (k + 1) * m = m + k * m := by rw [Nat.succ_mul, Nat.add_comm]
        omega
      rw [andShiftIter_spec k m eb' (fun idx => P idx ∧ P (idx + m)) hP' i hi']
      constructor
      · intro h j hj
        by_cases hjk : j ≤ k
        · exact (h j hjk).1
        · have hjeq : j = k + 1 := by omega
          subst hjeq
          have hk := (h k (Nat.le_refl k)).2
          have hc : i + k * m + m = i + (k + 1) * m := by rw [Nat.succ_mul, Nat.add_assoc]
          rwa [hc] at hk
      · intro h j hj
        refine ⟨h j (by omega), ?_⟩
        have hc : i + j * m + m = i + (j + 1) * m := by rw [Nat.succ_mul, Nat.add_assoc]
        rw [hc]
        exact h (j + 1) (by omega)

theorem hasAbelianPowerAtPeriod_eq_true_iff (N m limit : Nat) (xs : List Bool)
    (hN : 2 ≤ N) (hm : 1 ≤ m) (hlen : limit + N * m ≤ xs.length + 1) :
    hasAbelianPowerAtPeriod N m limit xs = true ↔
      ∃ start : Nat, start < limit ∧
        ∀ j : Nat, j < N →
          ((xs.drop (start + j * m)).take m).count false =
            ((xs.drop start).take m).count false := by
  unfold hasAbelianPowerAtPeriod
  dsimp only
  have hm_le : m ≤ xs.length := by
    have h1 : 1 * m < N * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  set wc := winCounts m xs
  have hwc_eq : wc = (List.range (xs.length + 1 - m)).map
      (fun i => ((xs.drop i).take m).count false) :=
    winCounts_eq_map m xs hm_le
  have hwc_len : wc.length = xs.length + 1 - m := by simp [hwc_eq]
  have hwc_get : ∀ i (hi : i < wc.length), wc[i]'hi = ((xs.drop i).take m).count false := by
    intro i hi
    simp [hwc_eq]
  set eq1 := List.zipWith (· == ·) wc (wc.drop m)
  have heq1_len : eq1.length = xs.length + 1 - 2 * m := by
    have hz : eq1.length = min wc.length (wc.drop m).length := List.length_zipWith
    rw [hz, List.length_drop, hwc_len]
    omega
  have heq1_spec : ∀ i, i < eq1.length →
      (eq1[i]? = some true ↔
        ((xs.drop i).take m).count false = ((xs.drop (i + m)).take m).count false) := by
    intro i hi
    have hi_wc : i < wc.length := by omega
    have him_wc : i + m < wc.length := by omega
    have hi_dr : i < (wc.drop m).length := by simp [hwc_len]; omega
    rw [List.getElem?_eq_getElem hi]
    have hz : eq1[i]'hi = (wc[i]'hi_wc == (wc.drop m)[i]'hi_dr) := List.getElem_zipWith
    rw [hz, Option.some.injEq, beq_iff_eq, hwc_get i hi_wc]
    have hdr : (wc.drop m)[i]'hi_dr = wc[i + m]'him_wc := by
      rw [List.getElem_drop]; congr 1; omega
    rw [hdr, hwc_get (i + m) him_wc]
  set eqAll := andShiftIter (N - 2) m eq1
  have hAll_len : eqAll.length = xs.length + 1 - N * m := by
    rw [andShiftIter_length, heq1_len]
    have hmul : 2 * m + (N - 2) * m = N * m := by
      rw [← Nat.add_mul]
      congr 1; omega
    omega
  have hlim_le : limit ≤ eqAll.length := by omega
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b, hb_mem, hb_id⟩
    simp only [id_eq] at hb_id
    subst hb_id
    rcases List.mem_iff_getElem.mp hb_mem with ⟨start, hst_len, hst_val⟩
    have htake_len : (eqAll.take limit).length = limit := by simp [hlim_le]
    have hst_lim : start < limit := by rw [← htake_len]; exact hst_len
    have hst_eqAll : start < eqAll.length := Nat.lt_of_lt_of_le hst_lim hlim_le
    have hst_all : start < eq1.length - (N - 2) * m := by
      have hlen_eq : eqAll.length = eq1.length - (N - 2) * m := andShiftIter_length (N - 2) m eq1
      omega
    have hget_true : eqAll[start]? = some true := by
      rw [List.getElem?_eq_getElem hst_eqAll]
      have ht : (eqAll.take limit)[start]'hst_len = eqAll[start]'hst_eqAll := List.getElem_take
      rw [← ht, hst_val]
    have hsteps := (andShiftIter_spec (N - 2) m eq1 _ heq1_spec start hst_all).mp hget_true
    refine ⟨start, hst_lim, ?_⟩
    intro j hj
    induction j with
    | zero => simp
    | succ j' ih =>
        have hstep := hsteps j' (by omega)
        have hc : start + j' * m + m = start + (j' + 1) * m := by
          rw [Nat.succ_mul, Nat.add_assoc]
        rw [hc] at hstep
        exact hstep.symm.trans (ih (by omega))
  · rintro ⟨start, hst_lim, hall⟩
    have hst_eqAll : start < eqAll.length := Nat.lt_of_lt_of_le hst_lim hlim_le
    have hst_all : start < eq1.length - (N - 2) * m := by
      have hlen_eq : eqAll.length = eq1.length - (N - 2) * m := andShiftIter_length (N - 2) m eq1
      omega
    have hsteps : ∀ j, j ≤ N - 2 →
        ((xs.drop (start + j * m)).take m).count false =
          ((xs.drop (start + j * m + m)).take m).count false := by
      intro j hj
      have h1 := hall j (by omega)
      have h2 := hall (j + 1) (by omega)
      have hc : start + j * m + m = start + (j + 1) * m := by rw [Nat.succ_mul, Nat.add_assoc]
      rw [hc, h1, h2]
    have hget_true := (andShiftIter_spec (N - 2) m eq1 _ heq1_spec start hst_all).mpr hsteps
    have hst_take : start < (eqAll.take limit).length := by simp [hlim_le, hst_lim]
    refine ⟨true, ?_, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨start, hst_take, ?_⟩
    rw [List.getElem_take]
    rw [List.getElem?_eq_getElem hst_eqAll, Option.some.injEq] at hget_true
    exact hget_true

theorem replicate_flatten_getElem {α : Type} (w : List α) (hw : 0 < w.length) :
    ∀ (reps i : Nat) (hi : i < ((List.replicate reps w).flatten).length),
      ((List.replicate reps w).flatten)[i]'hi = w[i % w.length]'(Nat.mod_lt i hw)
  | 0, _, hi => nomatch hi
  | reps + 1, i, hi => by
      simp only [List.replicate_succ, List.flatten_cons] at hi ⊢
      by_cases hlt : i < w.length
      · rw [List.getElem_append_left hlt]
        have hmod : i % w.length = i := Nat.mod_eq_of_lt hlt
        simp [hmod]
      · have hge : w.length ≤ i := Nat.le_of_not_lt hlt
        have hi' : i - w.length < ((List.replicate reps w).flatten).length := by
          rw [List.length_append] at hi; omega
        rw [List.getElem_append_right hge]
        rw [replicate_flatten_getElem w hw reps (i - w.length) hi']
        have hmod : (i - w.length) % w.length = i % w.length := by
          have heq : i = (i - w.length) + w.length := by omega
          conv_rhs => rw [heq, Nat.add_mod_right]
        congr 1

theorem repeatToLength_length (w : List Bool) (hw : 0 < w.length) (targetLen : Nat) :
    (repeatToLength w targetLen).length = targetLen := by
  unfold repeatToLength
  have hne : w.isEmpty = false := by
    cases w with
    | nil => simp at hw
    | cons _ _ => rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hbig : targetLen ≤ ((List.replicate (targetLen / w.length + 2) w).flatten).length := by
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, Nat.nsmul_eq_mul]
    have hdiv := Nat.div_add_mod targetLen w.length
    have hmod : targetLen % w.length < w.length := Nat.mod_lt targetLen hw
    have hm : (targetLen / w.length + 2) * w.length =
        w.length * (targetLen / w.length) + 2 * w.length := by
      rw [Nat.add_mul, Nat.mul_comm w.length]
    omega
  rw [List.length_take]
  omega

theorem repeatToLength_subword_eq_slice (w : List Bool) (hw : 0 < (w.map boolToFin2).length)
    (targetLen s m : Nat) (hbound : s + m ≤ targetLen) :
    (((repeatToLength w targetLen).drop s).take m).map boolToFin2 =
      sliceInfinite (periodicWord (w.map boolToFin2) hw) s m := by
  have hw0 : 0 < w.length := by simpa using hw
  have hrlen := repeatToLength_length w hw0 targetLen
  apply List.ext_getElem
  · simp [hrlen]; omega
  · intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop,
      sliceInfinite, List.getElem_range, periodicWord, List.length_map]
    unfold repeatToLength
    have hne : w.isEmpty = false := by
      cases w with
      | nil => simp at hw0
      | cons _ _ => rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hj_m : j < m := by simp at hj2; exact hj2
    have hflt : s + j < ((List.replicate (targetLen / w.length + 2) w).flatten).length := by
      have h1 : (repeatToLength w targetLen).length = targetLen := hrlen
      unfold repeatToLength at h1
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.length_take] at h1
      omega
    rw [List.getElem_take, replicate_flatten_getElem w hw0 _ (s + j) hflt]

/-- **Soundness and Completeness of `checkCyclicAvoidsBool`**:
For any `N ≥ 2` and binary word `w : List Bool`, `checkCyclicAvoidsBool N w = true` holds if and
only if `w.map boolToFin2` avoids abelian `N`-powers cyclically. -/
theorem checkCyclicAvoidsBool_iff (N : Nat) (hN : 2 ≤ N) (w : List Bool) :
    checkCyclicAvoidsBool N w = true ↔
      AvoidsAbelianPowersCyclically N (w.map boolToFin2) := by
  unfold checkCyclicAvoidsBool
  dsimp only
  by_cases hle1 : w.length ≤ 1
  · simp only [hle1, ↓reduceIte, beq_iff_eq]
    by_cases h0 : w.length = 0
    · constructor
      · intro h; omega
      · rintro ⟨hw, _⟩; simp [h0] at hw
    · have h1 : w.length = 1 := by omega
      constructor
      · intro _
        have hw : 0 < (w.map boolToFin2).length := by simp [h1]
        refine ⟨hw, fun u m hPow _ => ?_⟩
        have hm := hPow.2.1
        simp [h1]; omega
      · intro _; exact h1
  · simp only [hle1, ↓reduceIte]
    have hw0 : 0 < w.length := by omega
    have hw : 0 < (w.map boolToFin2).length := by simp; omega
    rw [avoidsAbelianPowersCyclically_iff_half_period N hN (w.map boolToFin2) hw]
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', List.length_map]
    set half := w.length / 2
    set ww := repeatToLength w (w.length + N * half)
    have hww_len : ww.length = w.length + N * half := repeatToLength_length w hw0 _
    have hPeriodEq : ∀ m : Nat, 1 ≤ m → m ≤ half →
        (hasAbelianPowerAtPeriod N m w.length ww = true ↔
          ∃ start : Nat, start < w.length ∧
            ∀ j : Nat, j < N →
              AbelianEquiv
                (sliceInfinite (periodicWord (w.map boolToFin2) hw) (start + j * m) m)
                (sliceInfinite (periodicWord (w.map boolToFin2) hw) start m)) := by
      intro m hm1 hm2
      have hlen_ok : w.length + N * m ≤ ww.length + 1 := by
        rw [hww_len]
        have hmul : N * m ≤ N * half := Nat.mul_le_mul_left N hm2
        omega
      rw [hasAbelianPowerAtPeriod_eq_true_iff N m w.length ww hN hm1 hlen_ok]
      constructor
      · rintro ⟨start, hst, hall⟩
        refine ⟨start, hst, fun j hj => ?_⟩
        rw [abelianEquiv_fin2_iff_count_zero (by simp)]
        have hsj := repeatToLength_subword_eq_slice w hw (w.length + N * half) (start + j * m) m (by
          have h1 : (j + 1) * m ≤ N * half := Nat.mul_le_mul (by omega) hm2
          have hc : start + j * m + m = start + (j + 1) * m := by rw [Nat.succ_mul, Nat.add_assoc]
          omega)
        have hs0 := repeatToLength_subword_eq_slice w hw (w.length + N * half) start m (by
          have h1 : 1 * m ≤ N * half := Nat.mul_le_mul (by omega) hm2
          omega)
        rw [← hsj, ← hs0, count_zero_map_boolToFin2, count_zero_map_boolToFin2]
        exact hall j hj
      · rintro ⟨start, hst, hall⟩
        refine ⟨start, hst, fun j hj => ?_⟩
        have heq0 := (abelianEquiv_fin2_iff_count_zero (by simp)).mp (hall j hj)
        have hsj := repeatToLength_subword_eq_slice w hw (w.length + N * half) (start + j * m) m (by
          have h1 : (j + 1) * m ≤ N * half := Nat.mul_le_mul (by omega) hm2
          have hc : start + j * m + m = start + (j + 1) * m := by rw [Nat.succ_mul, Nat.add_assoc]
          omega)
        have hs0 := repeatToLength_subword_eq_slice w hw (w.length + N * half) start m (by
          have h1 : 1 * m ≤ N * half := Nat.mul_le_mul (by omega) hm2
          omega)
        rw [← hsj, ← hs0, count_zero_map_boolToFin2, count_zero_map_boolToFin2] at heq0
        exact heq0
    constructor
    · intro hall m hm1 hm2 start hst hcontra
      have h1 := hall (m - 1) (by omega)
      have hm_eq : m - 1 + 1 = m := by omega
      rw [hm_eq] at h1
      have h2 := (hPeriodEq m hm1 hm2).mpr ⟨start, hst, hcontra⟩
      rw [h1] at h2
      cases h2
    · intro hall mIdx hmIdx
      by_cases hb : hasAbelianPowerAtPeriod N (mIdx + 1) w.length ww = true
      · exfalso
        rcases (hPeriodEq (mIdx + 1) (by omega) (by omega)).mp hb with ⟨start, hst, hcontra⟩
        exact hall (mIdx + 1) (by omega) (by omega) start hst hcontra
      · exact Bool.eq_false_iff.mpr hb

/-! ## Exhaustive Length-8 Obstruction (`𝒜(2) ≥ 5`) -/

/-- Binary-tree exhaustive check of length-`n` extensions of `acc` (recursion depth `n`). -/
def allExtensionsFailFour : Nat → List Bool → Bool
  | 0, acc => !(checkCyclicAvoidsBool 4 acc)
  | n + 1, acc =>
      allExtensionsFailFour n (false :: acc) && allExtensionsFailFour n (true :: acc)

theorem list_snoc_of_succ_length {α : Type} :
    ∀ (pref : List α) (n : Nat),
      pref.length = n + 1 →
      ∃ (u : List α) (b : α), pref = u ++ [b] ∧ u.length = n
  | [], _, hp => by simp at hp
  | [x], n, hp => by
      simp at hp
      subst hp
      exact ⟨[], x, rfl, rfl⟩
  | x :: y :: ys, 0, hp => by simp at hp
  | x :: y :: ys, n' + 1, hp => by
      have hxs : (y :: ys).length = n' + 1 := by
        simp only [List.length_cons] at hp ⊢
        omega
      rcases list_snoc_of_succ_length (y :: ys) n' hxs with ⟨u, b, heq, hulen⟩
      exact ⟨x :: u, b, by simp [heq], by simp [hulen]⟩

theorem allExtensionsFailFour_spec :
    ∀ (n : Nat) (acc : List Bool),
      allExtensionsFailFour n acc = true →
      ∀ (pref : List Bool), pref.length = n →
        checkCyclicAvoidsBool 4 (pref ++ acc) = false
  | 0, acc, h, pref, hp => by
      cases pref with
      | nil =>
          simp only [allExtensionsFailFour, Bool.not_eq_true'] at h
          simpa using h
      | cons _ _ => simp at hp
  | n + 1, acc, h, pref, hp => by
      simp only [allExtensionsFailFour, Bool.and_eq_true] at h
      rcases list_snoc_of_succ_length pref n hp with ⟨u, b, rfl, hulen⟩
      rw [List.append_assoc]
      cases b
      · exact allExtensionsFailFour_spec n (false :: acc) h.1 u hulen
      · exact allExtensionsFailFour_spec n (true :: acc) h.2 u hulen

theorem length_eight_no_bool_avoids_four :
    allExtensionsFailFour 8 [] = true := by
  decide

/-- No binary word of length `8` avoids abelian `4`-powers cyclically (OEIS `A334831`, `a(8) = 0`;
Peltomäki–Whiteland Theorem 1.1 lower bound). -/
theorem no_binary_length_eight_avoids_four :
    ¬ ∃ w : List (Fin 2), w.length = 8 ∧ AvoidsAbelianPowersCyclically 4 w := by
  rintro ⟨v, hvlen, hAv⟩
  let wb := v.map fin2ToBool
  have hwblen : wb.length = 8 := by simp [wb, hvlen]
  have hmap : wb.map boolToFin2 = v := map_boolToFin2_fin2ToBool v
  have hchk : checkCyclicAvoidsBool 4 wb = true := by
    rw [checkCyclicAvoidsBool_iff 4 (by decide) wb, hmap]
    exact hAv
  have hfalse := allExtensionsFailFour_spec 8 [] length_eight_no_bool_avoids_four wb hwblen
  rw [List.append_nil] at hfalse
  rw [hchk] at hfalse
  cases hfalse

theorem not_allLengthsAvoid_two_of_lt_five {N : Nat} (hN : N < 5) :
    ¬ AllLengthsAvoidAbelianPowersCyclically 2 N := by
  intro hAll
  have h4 : AllLengthsAvoidAbelianPowersCyclically 2 4 :=
    allLengthsAvoidAbelianPowersCyclically_mono (by omega) hAll
  rcases h4.2 8 (by decide) with ⟨w, hlen, hav⟩
  exact no_binary_length_eight_avoids_four ⟨w, hlen, hav⟩

end TruthMines.Results.CyclicAbelianPowers
