module

public import TruthMines.Results.CoveringCodeBounds.SplitRadixQuotientEngine

/-!
# Covering codes from pairs of block matrices

Each symbol consists of two vectors, possibly of different dimensions and
over different moduli. For each list of allowed error positions we compute
the two images separately. Their Cartesian product is a bitmap, with a row
for each syndrome of the first component. Taking the union over supports
keeps the same error positions on both sides.

A full bitmap also proves surjectivity, so the kernel size follows without
an independent rank certificate.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CoveringCodeBounds.Paired

/-- Each of the `n` symbols supplies `d` scalar columns of height `r` over
`ZMod p`. A column is encoded in base `p`, most significant digit first. -/
structure Check (p d r n : ℕ) where
  col : Fin n × Fin d → ℕ

variable {p d r n : ℕ}

/-- Matrix literal with one fixed-width vector of columns per coordinate. -/
def blocks (cols : Vector (Vector ℕ d) n) : Check p d r n :=
  ⟨fun j => (cols.get j.1).get j.2⟩

/-- The syndrome of a word in one component of the alphabet. -/
def Check.syndrome (H : Check p d r n) :
    (Fin n × Fin d → ZMod p) →+ (Fin r → ZMod p) where
  toFun w k := ∑ j, w j * decodeVec p r (H.col j) k
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]

private theorem single_column (H : Check p d r n) (j : Fin n × Fin d) (a : ℕ) :
    H.syndrome (fun k => if k = j then (a : ZMod p) else 0) =
      (a : ZMod p) • decodeVec p r (H.col j) := by
  funext k
  simp [Check.syndrome, ite_mul, smul_eq_mul]

def unionBits {α : Type} (l : List α) (f : α → ℕ) : ℕ :=
  l.foldr (fun a z => f a ||| z) 0

private theorem bit_union {α : Type} {l : List α} {f : α → ℕ} {u : ℕ}
    (h : (unionBits l f).testBit u = true) :
    ∃ a ∈ l, (f a).testBit u = true := by
  induction l with
  | nil => simp [unionBits] at h
  | cons a l ih =>
    change (f a ||| unionBits l f).testBit u = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ha | hl
    · exact ⟨a, List.mem_cons_self .., ha⟩
    obtain ⟨b, hb, hbit⟩ := ih hl
    exact ⟨b, List.mem_cons_of_mem _ hb, hbit⟩

/-- Traverse the image of the scalar columns in `l`, starting from the
encoded sum `z`. Each leaf contributes the bitmap `f` of the resulting sum. -/
def visit (H : Check p d r n) (f : ℕ → ℕ) :
    List (Fin n × Fin d) → ℕ → ℕ
  | [], z => f z
  | j :: l, z => unionBits (List.range p) fun a =>
      visit H f l (addBase p r z (scaleBase p r a (H.col j)))

private theorem visit_sound [NeZero p] (H : Check p d r n) (f : ℕ → ℕ)
    (l : List (Fin n × Fin d)) (z u : ℕ) (hz : z < p ^ r)
    (h : (visit H f l z).testBit u = true) :
    ∃ (v : ℕ) (w : Fin n × Fin d → ZMod p), v < p ^ r ∧
      (f v).testBit u = true ∧ decodeVec p r z + H.syndrome w = decodeVec p r v ∧
      ∀ j ∉ l, w j = 0 := by
  induction l generalizing z with
  | nil => exact ⟨z, 0, hz, h, by simp, by simp⟩
  | cons j l ih =>
    rw [visit] at h
    obtain ⟨a, _, ha⟩ := bit_union h
    obtain ⟨v, w, hv, hbit, he, hw⟩ :=
      ih _ (addBase_lt (Nat.pos_of_ne_zero (NeZero.ne p)) _ _ _) ha
    refine ⟨v, (fun k => if k = j then (a : ZMod p) else 0) + w, hv, hbit, ?_, ?_⟩
    · rw [map_add, single_column, ← add_assoc]
      rw [decodeVec_addBase, decodeVec_scaleBase] at he
      exact he
    · intro k hk
      simp only [List.mem_cons, not_or] at hk
      simp [hk.1, hw k hk.2]

private theorem in_image [NeZero p] (H : Check p d r n) (f : ℕ → ℕ)
    (s : List (Fin n)) (u : ℕ)
    (h : (visit H f (s ×ˢ List.finRange d) 0).testBit u = true) :
    ∃ (v : ℕ) (w : Fin n × Fin d → ZMod p), v < p ^ r ∧
      (f v).testBit u = true ∧ H.syndrome w = decodeVec p r v ∧
      ∀ i ∉ s, ∀ j, w (i, j) = 0 := by
  obtain ⟨v, w, hv, hbit, he, hw⟩ := visit_sound H f _ 0 u
    (Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne p))) h
  rw [decodeVec_zero, zero_add] at he
  exact ⟨v, w, hv, hbit, he, fun i hi j => hw _ (by simp [List.mem_product, hi])⟩

variable {q e t : ℕ}

/-- Pack the second image into the rows indexed by the first image. -/
def rectangle (A : Check p d r n) (B : Check q e t n) (s : List (Fin n)) : ℕ :=
  let row := visit B (fun v => 2 ^ v) (s ×ˢ List.finRange e) 0
  visit A (fun v => row <<< (v * q ^ t)) (s ×ˢ List.finRange d) 0

/-- It suffices to include a subfamily of the possible supports. -/
def bitmap (A : Check p d r n) (B : Check q e t n) (supports : List (List (Fin n))) : ℕ :=
  unionBits supports (rectangle A B)

abbrev Letter (p d q e : ℕ) := (Fin d → ZMod p) × (Fin e → ZMod q)

/-- Block diagonal parity check on the paired alphabet. -/
def joint (A : Check p d r n) (B : Check q e t n) :
    (Fin n → Letter p d q e) →+ (Fin r → ZMod p) × (Fin t → ZMod q) where
  toFun x := (A.syndrome (fun j => (x j.1).1 j.2), B.syndrome (fun j => (x j.1).2 j.2))
  map_zero' := Prod.ext (map_zero A.syndrome) (map_zero B.syndrome)
  map_add' x y := Prod.ext (map_add A.syndrome (fun j => (x j.1).1 j.2) (fun j => (y j.1).1 j.2))
    (map_add B.syndrome (fun j => (x j.1).2 j.2) (fun j => (y j.1).2 j.2))

variable [NeZero p] [NeZero q]

theorem sparse_preimage (A : Check p d r n) (B : Check q e t n) (R : ℕ)
    (supports : List (List (Fin n)))
    (short : supports.all (fun s => decide (s.length ≤ R)) = true)
    (full : bitmap A B supports = 2 ^ (p ^ r * q ^ t) - 1)
    (y : (Fin r → ZMod p) × (Fin t → ZMod q)) :
    ∃ (w : Fin n → Letter p d q e) (s : List (Fin n)), joint A B w = y ∧
      s.length ≤ R ∧ ∀ i ∉ s, w i = 0 := by
  let u := encodeVec y.1 * q ^ t + encodeVec y.2
  have bit : (bitmap A B supports).testBit u = true := by
    rw [full, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (mul_add_lt_mul (encodeVec_lt y.1) (encodeVec_lt y.2))
  unfold bitmap at bit
  obtain ⟨s, hs, hrect⟩ := bit_union bit
  unfold rectangle at hrect
  obtain ⟨a, x, _, ha, hx, hx0⟩ := in_image A _ s u hrect
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨b, z, hb, he, hz, hz0⟩ := in_image B _ s _ ha.2
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at he
  have hu : a * q ^ t + b = u := by have := ha.1; omega
  have ea : a = encodeVec y.1 := by
    rw [← mul_add_div_of_lt (u := a) hb, hu]
    exact mul_add_div_of_lt (encodeVec_lt y.2)
  have eb : b = encodeVec y.2 := by
    rw [← mul_add_mod_of_lt (u := a) hb, hu]
    exact mul_add_mod_of_lt (encodeVec_lt y.2)
  rw [ea, decodeVec_encodeVec] at hx
  rw [eb, decodeVec_encodeVec] at hz
  refine ⟨fun i => (fun j => x (i,j), fun j => z (i,j)), s, Prod.ext hx hz,
    of_decide_eq_true (List.all_eq_true.mp short s hs), ?_⟩
  intro i hi
  exact Prod.ext (funext (hx0 i hi)) (funext (hz0 i hi))

/-- A full bitmap certifies an exact-size code. The identity `size` allows
the certificate to specify the cardinality without division. -/
theorem hasExactCoveringCode_of_bitmap (A : Check p d r n) (B : Check q e t n)
    (R M : ℕ) (size : M * (p ^ r * q ^ t) = (p ^ d * q ^ e) ^ n)
    (supports : List (List (Fin n)))
    (short : supports.all (fun s => decide (s.length ≤ R)) = true)
    (full : bitmap A B supports = 2 ^ (p ^ r * q ^ t) - 1) :
    HasExactCoveringCode (p ^ d * q ^ e) n R M := by
  let G := Fin n → Letter p d q e
  let Q := (Fin r → ZMod p) × (Fin t → ZMod q)
  let π := joint A B
  have surj : Function.Surjective π := by
    intro y
    obtain ⟨w, _, hw, _⟩ := sparse_preimage A B R supports short full y
    exact ⟨w, hw⟩
  let enc : Letter p d q e ≃ Fin (p ^ d * q ^ e) :=
    Fintype.equivOfCardEq (by simp [Letter, ZMod.card])
  let encode : G ≃ Word (p ^ d * q ^ e) n := Equiv.piCongrRight fun _ => enc
  let K := Finset.univ.filter fun w : G => π w = 0
  refine ⟨K.map encode.toEmbedding, ?_, ?_⟩
  · rw [Finset.card_map]
    have h := card_ker_mul_card_eq π _ (Function.rightInverse_surjInv surj)
    have hQ : Fintype.card Q = p ^ r * q ^ t := by simp [Q, ZMod.card]
    have hG : Fintype.card G = (p ^ d * q ^ e) ^ n := by
      simp [G, Letter, ZMod.card]
    rw [Fintype.card_subtype, hQ, hG, ← size] at h
    exact Nat.mul_right_cancel (Nat.mul_pos (Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)))
      (Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)))) h
  · intro x
    let z := encode.symm x
    obtain ⟨w, s, hw, hs, hw0⟩ := sparse_preimage A B R supports short full (π z)
    refine ⟨encode (z - w), Finset.mem_map.mpr ⟨z - w, ?_, rfl⟩, ?_⟩
    · change π w = π z at hw
      simp [K, map_sub, hw]
    · have hsub : (Finset.univ.filter fun i => x i ≠ encode (z - w) i) ⊆ s.toFinset := by
        intro i hi
        by_contra h
        have h0 := hw0 i (by simpa using h)
        apply (Finset.mem_filter.mp hi).2
        have hz : enc (z i) = x i := congrFun (encode.apply_symm_apply x) i
        change x i = enc (z i - w i)
        rw [h0, sub_zero, hz]
      exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le s).trans hs)

end TruthMines.Results.CoveringCodeBounds.Paired
