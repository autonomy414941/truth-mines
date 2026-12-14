module

public import TruthMines.EdgeInducibility55.PTree
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Tactic.Positivity

/-!
# Horner Base-`B` SIMD Sum-of-Squares Matrix Verification

Verifies an exact integer positive-semidefinite factorization
`Q(a, b) = ∑_{(w, u) ∈ sqs} w * (u[a] - off) * (u[b] - off)` (`w : Nat`) inside Lean's pure
kernel (`decide +kernel`) by packing each vector `u : List Nat` into a single base-`B` GMP
`Nat` (`packVec B u`), accumulating each column of `L D Lᵀ` in `O(rank)` native `Nat.mul`/`Nat.add`
operations without carries, and proving non-negativity of the induced quadratic form over `ℤ`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.EdgeInducibility55

/-- Horner base-`B` packing of a list of natural numbers into a single `Nat`. -/
def packVec (B : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + B * packVec B ds

/-- Base-`B` unpacking of `m` limbs from a `Nat`. -/
def unpackVec (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | m + 1, U => (U % B) :: unpackVec B m (U / B)

theorem packVec_zero_replicate (B : Nat) : ∀ n : Nat, packVec B (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate, packVec, packVec_zero_replicate B n]

theorem packVec_scale (B c : Nat) :
    ∀ ds : List Nat, c * packVec B ds = packVec B (ds.map (c * ·))
  | [] => by simp [packVec]
  | d :: ds => by
    simp only [packVec, List.map_cons]
    rw [← packVec_scale B c ds]
    ring

theorem packVec_zipWith_add (B : Nat) :
    ∀ (xs ys : List Nat), xs.length = ys.length →
      packVec B xs + packVec B ys = packVec B (List.zipWith (· + ·) xs ys)
  | [], [], _ => by simp [packVec]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [packVec, List.zipWith_cons_cons]
    rw [← packVec_zipWith_add B xs ys h]
    ring

theorem unpackVec_packVec {B : Nat} (hB : 0 < B) :
    ∀ (ds : List Nat), (∀ d ∈ ds, d < B) → unpackVec B ds.length (packVec B ds) = ds
  | [], _ => rfl
  | d :: ds, hlt => by
    have hd : d < B := hlt d List.mem_cons_self
    have hds : ∀ x ∈ ds, x < B := fun x hx => hlt x (List.mem_cons_of_mem d hx)
    simp only [List.length_cons, unpackVec, packVec]
    have hmod : (d + B * packVec B ds) % B = d := by
      rw [Nat.mul_comm B, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
    have hdiv : (d + B * packVec B ds) / B = packVec B ds := by
      rw [Nat.mul_comm B, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hd, Nat.zero_add]
    rw [hmod, hdiv, unpackVec_packVec hB ds hds]

/-- Exact coordinatewise linear combination `∑ (c, u) ∈ items, c • u` of length-`nf` lists. -/
def linCombVec (nf : Nat) : List (Nat × List Nat) → List Nat
  | [] => List.replicate nf 0
  | (c, u) :: rest => List.zipWith (· + ·) (u.map (c * ·)) (linCombVec nf rest)

theorem linCombVec_length (nf : Nat) :
    ∀ (items : List (Nat × List Nat)),
      (∀ p ∈ items, p.2.length = nf) → (linCombVec nf items).length = nf
  | [], _ => List.length_replicate
  | (c, u) :: rest, hlen => by
    have hu : u.length = nf := hlen (c, u) List.mem_cons_self
    have hrest : (linCombVec nf rest).length = nf :=
      linCombVec_length nf rest (fun p hp => hlen p (List.mem_cons_of_mem _ hp))
    simp [linCombVec, hu, hrest]

theorem packVec_linCombVec (B nf : Nat) :
    ∀ (items : List (Nat × List Nat)),
      (∀ p ∈ items, p.2.length = nf) →
      packVec B (linCombVec nf items) =
        items.foldr (fun p acc => p.1 * packVec B p.2 + acc) 0
  | [], _ => by simp [linCombVec, packVec_zero_replicate]
  | (c, u) :: rest, hlen => by
    have hu : u.length = nf := hlen (c, u) List.mem_cons_self
    have hrest_fn : ∀ p ∈ rest, p.2.length = nf :=
      fun p hp => hlen p (List.mem_cons_of_mem _ hp)
    have hrest_len : (linCombVec nf rest).length = nf := linCombVec_length nf rest hrest_fn
    simp only [linCombVec, List.foldr_cons]
    rw [← packVec_zipWith_add B (u.map (c * ·)) (linCombVec nf rest) (by simp [hu, hrest_len]),
      ← packVec_scale B c u, packVec_linCombVec B nf rest hrest_fn]

private lemma getD_zipWith_add :
    ∀ (xs ys : List Nat) (a : Nat),
      xs.length = ys.length →
      (List.zipWith (· + ·) xs ys).getD a 0 = xs.getD a 0 + ys.getD a 0
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: xs, _ :: ys, a + 1, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    exact getD_zipWith_add xs ys a h

private lemma getD_map_mul (c : Nat) :
    ∀ (xs : List Nat) (a : Nat), (xs.map (c * ·)).getD a 0 = c * xs.getD a 0
  | [], _ => by simp
  | _ :: _, 0 => rfl
  | _ :: xs, a + 1 => getD_map_mul c xs a

private lemma getD_replicate_zero :
    ∀ (n a : Nat), (List.replicate n 0).getD a 0 = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, a + 1 => getD_replicate_zero n a

theorem getD_linCombVec (nf a : Nat) :
    ∀ (items : List (Nat × List Nat)),
      (∀ p ∈ items, p.2.length = nf) →
      (linCombVec nf items).getD a 0 =
        items.foldr (fun p acc => p.1 * p.2.getD a 0 + acc) 0
  | [], _ => by
    dsimp [linCombVec, List.foldr]
    exact getD_replicate_zero nf a
  | (c, u) :: rest, hlen => by
    have hu : u.length = nf := hlen (c, u) List.mem_cons_self
    have hrest_fn : ∀ p ∈ rest, p.2.length = nf :=
      fun p hp => hlen p (List.mem_cons_of_mem _ hp)
    have hrest_len : (linCombVec nf rest).length = nf := linCombVec_length nf rest hrest_fn
    simp only [linCombVec, List.foldr_cons]
    rw [getD_zipWith_add (u.map (c * ·)) (linCombVec nf rest) a (by simp [hu, hrest_len]),
      getD_map_mul c u a, getD_linCombVec nf a rest hrest_fn]

private lemma mem_of_getD_or_zero :
    ∀ (xs : List Nat) (a : Nat), xs.getD a 0 = 0 ∨ xs.getD a 0 ∈ xs
  | [], _ => Or.inl rfl
  | x :: _, 0 => Or.inr List.mem_cons_self
  | x :: xs, a + 1 => by
    rcases mem_of_getD_or_zero xs a with h0 | hmem
    · exact Or.inl h0
    · exact Or.inr (List.mem_cons_of_mem x hmem)

private lemma mem_lt_of_getD_le (B : Nat) (hB : 0 < B) :
    ∀ (xs : List Nat), (∀ a < xs.length, xs.getD a 0 < B) → ∀ d ∈ xs, d < B
  | [], _, _, h => by simp at h
  | _ :: xs, ha, d, hd => by
    rcases List.mem_cons.mp hd with rfl | hmem
    · exact ha 0 (by simp)
    · exact mem_lt_of_getD_le B hB xs (fun a hlt => ha (a + 1) (by simp [hlt])) d hmem

theorem linCombVec_getD_le (nf M a : Nat) :
    ∀ (items : List (Nat × List Nat)),
      (∀ p ∈ items, p.2.length = nf ∧ ∀ x ∈ p.2, x ≤ M) →
      (linCombVec nf items).getD a 0 ≤
        (items.foldr (fun p acc => p.1 + acc) 0) * M
  | [], _ => by
    dsimp [linCombVec, List.foldr]
    rw [getD_replicate_zero]
    simp
  | (c, u) :: rest, h => by
    have hlen : ∀ p ∈ (c, u) :: rest, p.2.length = nf := fun p hp => (h p hp).1
    rw [getD_linCombVec nf a ((c, u) :: rest) hlen]
    simp only [List.foldr_cons]
    have hcu := h (c, u) List.mem_cons_self
    have hu_le : u.getD a 0 ≤ M := by
      rcases mem_of_getD_or_zero u a with h0 | hm
      · rw [h0]; exact Nat.zero_le M
      · exact hcu.2 _ hm
    have h1 : c * u.getD a 0 ≤ c * M := Nat.mul_le_mul_left c hu_le
    have h2 : (linCombVec nf rest).getD a 0 ≤
        (rest.foldr (fun p acc => p.1 + acc) 0) * M :=
      linCombVec_getD_le nf M a rest (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hlen_rest : ∀ p ∈ rest, p.2.length = nf :=
      fun p hp => (h p (List.mem_cons_of_mem _ hp)).1
    rw [getD_linCombVec nf a rest hlen_rest] at h2
    calc c * u.getD a 0 + rest.foldr (fun p acc => p.1 * p.2.getD a 0 + acc) 0
        ≤ c * M + (rest.foldr (fun p acc => p.1 + acc) 0) * M := Nat.add_le_add h1 h2
      _ = (c + rest.foldr (fun p acc => p.1 + acc) 0) * M := by ring

/-- Symmetric matrix lookup from an upper-triangular packed `PTree Int`. -/
def symQ (Q : PTree Int) (a b : Nat) : Int :=
  let lo := min a b
  let hi := max a b
  Q.lookup 0 (hi * (hi + 1) / 2 + lo)

theorem symQ_symm (Q : PTree Int) (a b : Nat) : symQ Q a b = symQ Q b a := by
  unfold symQ
  rw [Nat.min_comm, Nat.max_comm]

theorem symQ_of_le (Q : PTree Int) {a b : Nat} (hab : a ≤ b) :
    symQ Q a b = Q.lookup 0 (b * (b + 1) / 2 + a) := by
  unfold symQ
  rw [Nat.min_eq_left hab, Nat.max_eq_right hab]

/-- Pure-kernel base-`B` SIMD verifier checking `Q = ∑_{(w, u) ∈ sqs} w • (u - off) (u - off)ᵀ`. -/
def checkPackedSOS (nf B off M : Nat) (Q : PTree Int)
    (sqs : List (Nat × List Nat)) : Bool :=
  let S0 := sqs.foldr (fun p acc => p.1 + acc) 0
  decide (0 < B) &&
  decide (S0 * M < B) &&
  decide ((S0 * M) * M < B) &&
  sqs.all (fun p => (p.2.length == nf) && p.2.all (fun x => decide (x ≤ M))) &&
  let packed := sqs.map (fun p => (p.1, p.2, packVec B p.2))
  let P1 := packed.foldr (fun t acc => t.1 * t.2.2 + acc) 0
  let S1 := unpackVec B nf P1
  (List.range nf).all (fun b =>
    let P2b := packed.foldr (fun t acc => (t.1 * t.2.1.getD b 0) * t.2.2 + acc) 0
    let rowb := unpackVec B nf P2b
    (List.range (b + 1)).all (fun a =>
      Q.lookup 0 (b * (b + 1) / 2 + a) ==
        (rowb.getD a 0 : Int) - (off : Int) * (S1.getD a 0 : Int) -
          (off : Int) * (S1.getD b 0 : Int) + (S0 : Int) * (off : Int) * (off : Int)))

private lemma foldr_packed_P1 (B : Nat) :
    ∀ (sqs : List (Nat × List Nat)),
      (sqs.map (fun p => (p.1, p.2, packVec B p.2))).foldr (fun t acc => t.1 * t.2.2 + acc) 0 =
        sqs.foldr (fun p acc => p.1 * packVec B p.2 + acc) 0
  | [] => rfl
  | _ :: rest => by
    dsimp [List.map, List.foldr]
    rw [foldr_packed_P1 B rest]

private lemma foldr_packed_P2 (B b : Nat) :
    ∀ (sqs : List (Nat × List Nat)),
      (sqs.map (fun p => (p.1, p.2, packVec B p.2))).foldr
        (fun t acc => (t.1 * t.2.1.getD b 0) * t.2.2 + acc) 0 =
      (sqs.map (fun p => (p.1 * p.2.getD b 0, p.2))).foldr
        (fun p acc => p.1 * packVec B p.2 + acc) 0
  | [] => rfl
  | _ :: rest => by
    dsimp [List.map, List.foldr]
    rw [foldr_packed_P2 B b rest]

private lemma foldr_sos_symm (off a b : Nat) :
    ∀ (sqs : List (Nat × List Nat)),
      sqs.foldr (fun p acc =>
        (p.1 : Int) * ((p.2.getD b 0 : Int) - (off : Int)) *
          ((p.2.getD a 0 : Int) - (off : Int)) + acc) 0 =
      sqs.foldr (fun p acc =>
        (p.1 : Int) * ((p.2.getD a 0 : Int) - (off : Int)) *
          ((p.2.getD b 0 : Int) - (off : Int)) + acc) 0
  | [] => rfl
  | _ :: rest => by
    dsimp [List.foldr]
    rw [foldr_sos_symm off a b rest]
    ring

private lemma foldr_sqsb_le (M b : Nat) :
    ∀ (sqs : List (Nat × List Nat)),
      (∀ p ∈ sqs, ∀ x ∈ p.2, x ≤ M) →
      (sqs.map (fun p => (p.1 * p.2.getD b 0, p.2))).foldr (fun q acc => q.1 + acc) 0 ≤
        (sqs.foldr (fun p acc => p.1 + acc) 0) * M
  | [], _ => by simp
  | p :: rest, h => by
    have hp := h p List.mem_cons_self
    have hu_le : p.2.getD b 0 ≤ M := by
      rcases mem_of_getD_or_zero p.2 b with h0 | hm
      · rw [h0]; exact Nat.zero_le M
      · exact hp _ hm
    dsimp [List.map, List.foldr]
    have h1 : p.1 * p.2.getD b 0 ≤ p.1 * M := Nat.mul_le_mul_left p.1 hu_le
    have h2 := foldr_sqsb_le M b rest (fun r hr => h r (List.mem_cons_of_mem _ hr))
    calc p.1 * p.2.getD b 0 +
          (rest.map (fun p => (p.1 * p.2.getD b 0, p.2))).foldr (fun q acc => q.1 + acc) 0
        ≤ p.1 * M + (rest.foldr (fun q acc => q.1 + acc) 0) * M := Nat.add_le_add h1 h2
      _ = (p.1 + rest.foldr (fun q acc => q.1 + acc) 0) * M := by ring

private lemma foldr_sqsb_mul (a b : Nat) :
    ∀ (sqs : List (Nat × List Nat)),
      (sqs.map (fun p => (p.1 * p.2.getD b 0, p.2))).foldr
        (fun q acc => q.1 * q.2.getD a 0 + acc) 0 =
      sqs.foldr (fun p acc => (p.1 * p.2.getD b 0) * p.2.getD a 0 + acc) 0
  | [] => rfl
  | _ :: rest => by
    dsimp [List.map, List.foldr]
    rw [foldr_sqsb_mul a b rest]

private lemma foldr_sos_expand (off a b : Nat) :
    ∀ (sqs : List (Nat × List Nat)),
      ((sqs.foldr (fun p acc => (p.1 * p.2.getD b 0) * p.2.getD a 0 + acc) 0 : Nat) : Int) -
        (off : Int) * ((sqs.foldr (fun p acc => p.1 * p.2.getD a 0 + acc) 0 : Nat) : Int) -
        (off : Int) * ((sqs.foldr (fun p acc => p.1 * p.2.getD b 0 + acc) 0 : Nat) : Int) +
        ((sqs.foldr (fun p acc => p.1 + acc) 0 : Nat) : Int) * (off : Int) * (off : Int) =
      sqs.foldr (fun p acc =>
        (p.1 : Int) * ((p.2.getD a 0 : Int) - (off : Int)) *
          ((p.2.getD b 0 : Int) - (off : Int)) + acc) 0
  | [] => by simp
  | (w, u) :: rest => by
    simp only [List.foldr_cons, Nat.cast_add, Nat.cast_mul]
    rw [← foldr_sos_expand off a b rest]
    ring

theorem checkPackedSOS_eq {nf B off M : Nat} {Q : PTree Int}
    {sqs : List (Nat × List Nat)}
    (hchk : checkPackedSOS nf B off M Q sqs = true) :
    ∀ {a b : Nat}, a < nf → b < nf →
      symQ Q a b =
        sqs.foldr (fun p acc =>
          (p.1 : Int) * ((p.2.getD a 0 : Int) - (off : Int)) *
            ((p.2.getD b 0 : Int) - (off : Int)) + acc) 0 := by
  intro a b ha hb
  wlog hab : a ≤ b generalizing a b
  · have hba : b ≤ a := by omega
    rw [symQ_symm, this hb ha hba]
    exact foldr_sos_symm off a b sqs
  unfold checkPackedSOS at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hB, hSM1⟩, hSM2⟩, hsqs⟩, hrows⟩
  have hlen1 : ∀ p ∈ sqs, p.2.length = nf := fun p hp => (hsqs p hp).1
  have hbound1 : ∀ p ∈ sqs, p.2.length = nf ∧ ∀ x ∈ p.2, x ≤ M :=
    fun p hp => ⟨(hsqs p hp).1, (hsqs p hp).2⟩
  have hS1_eq :
      unpackVec B nf ((sqs.map (fun p => (p.1, p.2, packVec B p.2))).foldr
        (fun t acc => t.1 * t.2.2 + acc) 0) = linCombVec nf sqs := by
    rw [foldr_packed_P1, ← packVec_linCombVec B nf sqs hlen1]
    have hlc_len := linCombVec_length nf sqs hlen1
    have hup := unpackVec_packVec hB (linCombVec nf sqs) (by
      apply mem_lt_of_getD_le B hB
      intro k _
      exact Nat.lt_of_le_of_lt (linCombVec_getD_le nf M k sqs hbound1) hSM1)
    rwa [hlc_len] at hup
  let sqsb := sqs.map (fun p => (p.1 * p.2.getD b 0, p.2))
  have hlen2 : ∀ q ∈ sqsb, q.2.length = nf := by
    intro q hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact (hsqs p hp).1
  have hbound2 : ∀ q ∈ sqsb, q.2.length = nf ∧ ∀ x ∈ q.2, x ≤ M := by
    intro q hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact ⟨(hsqs p hp).1, (hsqs p hp).2⟩
  have hS0b_le : sqsb.foldr (fun q acc => q.1 + acc) 0 ≤
      (sqs.foldr (fun p acc => p.1 + acc) 0) * M :=
    foldr_sqsb_le M b sqs (fun p hp => (hsqs p hp).2)
  have hrowb_eq :
      unpackVec B nf ((sqs.map (fun p => (p.1, p.2, packVec B p.2))).foldr
        (fun t acc => (t.1 * t.2.1.getD b 0) * t.2.2 + acc) 0) = linCombVec nf sqsb := by
    rw [foldr_packed_P2, ← packVec_linCombVec B nf sqsb hlen2]
    have hlc_len := linCombVec_length nf sqsb hlen2
    have hup := unpackVec_packVec hB (linCombVec nf sqsb) (by
      apply mem_lt_of_getD_le B hB
      intro k _
      have hk := linCombVec_getD_le nf M k sqsb hbound2
      exact Nat.lt_of_le_of_lt (Nat.le_trans hk (Nat.mul_le_mul_right M hS0b_le)) hSM2)
    rwa [hlc_len] at hup
  have hentry := hrows b hb a (Nat.lt_succ_of_le hab)
  rw [symQ_of_le Q hab, hentry, hS1_eq, hrowb_eq]
  rw [getD_linCombVec nf a sqs hlen1, getD_linCombVec nf b sqs hlen1,
    getD_linCombVec nf a sqsb hlen2, foldr_sqsb_mul a b sqs]
  exact foldr_sos_expand off a b sqs

private lemma foldr_quadForm_nonneg (nf off : Nat) (cnt : Nat → Int) :
    ∀ (sqs : List (Nat × List Nat)),
      0 ≤ ∑ a ∈ Finset.range nf, ∑ b ∈ Finset.range nf,
        (sqs.foldr (fun p acc =>
          (p.1 : Int) * ((p.2.getD a 0 : Int) - (off : Int)) *
            ((p.2.getD b 0 : Int) - (off : Int)) + acc) 0) * cnt a * cnt b
  | [] => by simp
  | (w, u) :: rest => by
    have ih := foldr_quadForm_nonneg nf off cnt rest
    let R_fn (a b : Nat) : Int :=
      rest.foldr (fun p (acc : Int) =>
        (p.1 : Int) * ((p.2.getD a 0 : Int) - (off : Int)) *
          ((p.2.getD b 0 : Int) - (off : Int)) + acc) (0 : Int)
    set S : Int := ∑ a ∈ Finset.range nf, ((u.getD a 0 : Int) - (off : Int)) * cnt a
    have hsplit :
        (∑ a ∈ Finset.range nf, ∑ b ∈ Finset.range nf,
          (((w : Int) * ((u.getD a 0 : Int) - (off : Int)) *
              ((u.getD b 0 : Int) - (off : Int)) + R_fn a b) * cnt a * cnt b)) =
        (w : Int) * (S * S) +
          ∑ a ∈ Finset.range nf, ∑ b ∈ Finset.range nf, R_fn a b * cnt a * cnt b := by
      have h1 :
          (∑ a ∈ Finset.range nf, ∑ b ∈ Finset.range nf,
            (((w : Int) * ((u.getD a 0 : Int) - (off : Int)) *
                ((u.getD b 0 : Int) - (off : Int)) + R_fn a b) * cnt a * cnt b)) =
          (∑ a ∈ Finset.range nf, ∑ b ∈ Finset.range nf,
            ((w : Int) * ((u.getD a 0 : Int) - (off : Int)) *
              ((u.getD b 0 : Int) - (off : Int)) * cnt a * cnt b)) +
          (∑ a ∈ Finset.range nf, ∑ b ∈ Finset.range nf, R_fn a b * cnt a * cnt b) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun b _ => by ring)
      rw [h1]
      refine congrArg (fun (z : Int) =>
        z + ∑ a ∈ Finset.range nf, ∑ b ∈ Finset.range nf, R_fn a b * cnt a * cnt b) ?_
      dsimp [S]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => by ring)
    simp only [List.foldr_cons]
    change 0 ≤ ∑ a ∈ Finset.range nf, ∑ b ∈ Finset.range nf,
      (((w : Int) * ((u.getD a 0 : Int) - (off : Int)) *
          ((u.getD b 0 : Int) - (off : Int)) + R_fn a b) * cnt a * cnt b)
    rw [hsplit]
    have hterm : (w : Int) * (S * S) = (w : Int) * S ^ 2 := by ring
    rw [hterm]
    have hpos : (0 : Int) ≤ (w : Int) * S ^ 2 := by positivity
    exact Int.add_nonneg hpos ih

/-- **Main SIMD SOS Soundness Theorem**: if `checkPackedSOS nf B off M Q sqs = true`, then for
every integer weight vector `cnt : Nat → Int`, the quadratic form `cntᵀ Q cnt` is non-negative! -/
theorem quadForm_nonneg_of_checkPackedSOS {nf B off M : Nat} {Q : PTree Int}
    {sqs : List (Nat × List Nat)}
    (hchk : checkPackedSOS nf B off M Q sqs = true) (cnt : Nat → Int) :
    0 ≤ ∑ a ∈ Finset.range nf, ∑ b ∈ Finset.range nf, symQ Q a b * cnt a * cnt b := by
  have heq :
      (∑ a ∈ Finset.range nf, ∑ b ∈ Finset.range nf, symQ Q a b * cnt a * cnt b) =
      ∑ a ∈ Finset.range nf, ∑ b ∈ Finset.range nf,
        (sqs.foldr (fun p acc =>
          (p.1 : Int) * ((p.2.getD a 0 : Int) - (off : Int)) *
            ((p.2.getD b 0 : Int) - (off : Int)) + acc) 0) * cnt a * cnt b := by
    refine Finset.sum_congr rfl (fun a ha => ?_)
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [checkPackedSOS_eq hchk (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)]
  rw [heq]
  exact foldr_quadForm_nonneg nf off cnt sqs

end TruthMines.EdgeInducibility55
