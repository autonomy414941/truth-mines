module

public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import TruthMines.Results.ZarembaHyperbinaryRadical.ContinuedFractionBridge


set_option autoImplicit false

/-!
# Half-Integer Continuant Pair Engine at Hensley's Partial-Quotient Bound `4`

This module develops the `2 × 2` continuant pair-folding calculus at Hensley's partial-quotient
bound `M = 4` (`HalfPair4 q`), proving exact closure under all eight integer and half-integer
quadratic multipliers

`μ ∈ {3/2, 2, 5/2, 3, 7/2, 4, 9/2, 5}` (`q ↦ μ · q²`),

together with a kernel-accelerated `ℕ`-matrix verifier (`NatMat2`, `checkHalfPair4`,
`checkSingle4`) and three general dyadic shell-induction engines covering `(2 p)^n`, `(4 p)^n`,
and `(2 p^2)^n` (`p ∈ {3, 5}`).
-/

@[expose] public section

namespace TruthMines.Results.ZarembaFourPowers

open TruthMines.Results.ZarembaHyperbinaryRadical

/-! ### Section 1. Nonnegative `2 × 2` Continuant Evaluator (`NatMat2`) -/

/-- Nonnegative `2 × 2` matrix `[[a, b], [c, d]]` for fast kernel evaluation over `ℕ`. -/
structure NatMat2 where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq, Repr

/-- Cast `NatMat2` to the signed continuant matrix `Mat2`. -/
def NatMat2.toMat2 (M : NatMat2) : Mat2 :=
  ⟨(M.a : ℤ), (M.b : ℤ), (M.c : ℤ), (M.d : ℤ)⟩

/-- Pure `ℕ` continuant product `elemMat c₁ · … · elemMat cᵣ`. -/
def wordMatNat : List ℕ → NatMat2
  | [] => ⟨1, 0, 0, 1⟩
  | k :: ks =>
    let M := wordMatNat ks
    ⟨k * M.a + M.c, k * M.b + M.d, M.a, M.b⟩

theorem wordMatNat_toMat2 (w : List ℕ) : (wordMatNat w).toMat2 = wordMat w := by
  induction w with
  | nil => rfl
  | cons k ks ih =>
    rw [wordMat_cons, ← ih]
    ext <;> simp [wordMatNat, NatMat2.toMat2, elemMat, Mat2.mul]

/-! ### Section 2. Boundary Shapes and `HalfPair4` Definition -/

/-- Every entry of `w` lies in `{1, 2, 3, 4}`. -/
def IsDigits4 (w : List ℕ) : Prop :=
  ∀ x ∈ w, 1 ≤ x ∧ x ≤ 4

/-- Lower-half prefix shape (`a / q ∈ (1/5, 1/2)`): starts with `a₁ ∈ {2, 3, 4}` and has length
at least `4`. -/
def StartA4 (w : List ℕ) : Prop :=
  ∃ a₁ a₂ : ℕ, ∃ rest : List ℕ,
    2 ≤ a₁ ∧ a₁ ≤ 4 ∧ 2 ≤ rest.length ∧ w = a₁ :: a₂ :: rest

/-- Upper-half prefix shape (`a / q ∈ (1/2, 4/5)`): starts with `1 :: c :: …` (`c ∈ {1, 2, 3}`)
and has length at least `4`. -/
def StartB4 (w : List ℕ) : Prop :=
  ∃ c : ℕ, ∃ rest : List ℕ,
    1 ≤ c ∧ c ≤ 3 ∧ 2 ≤ rest.length ∧ w = 1 :: c :: rest

/-- Canonical even-length suffix shape: ends with `k ∈ {2, 3, 4}` after a prefix of length `≥ 3`. -/
def EndA4 (w : List ℕ) : Prop :=
  ∃ init : List ℕ, ∃ k : ℕ,
    3 ≤ init.length ∧ 2 ≤ k ∧ k ≤ 4 ∧ w = init ++ [k]

/-- Split-tail even-length suffix shape: ends with `[c, 1]` (`c ∈ {1, 2, 3}`) after a prefix of
length `≥ 2`. -/
def EndB4 (w : List ℕ) : Prop :=
  ∃ init : List ℕ, ∃ c : ℕ,
    2 ≤ init.length ∧ 1 ≤ c ∧ c ≤ 3 ∧ w = init ++ [c, 1]

/-- **Half-integer continuant pair at bound `4` (`HalfPair4 q`)**: two bound-`4` words `w, v`
with determinant `+1` and common positive denominator `q`, whose numerators differ by `q / 2` and
whose reversed numerators differ by `± q / 2` with matched boundary shapes. -/
def HalfPair4 (q : ℕ) : Prop :=
  1 ≤ q ∧
  ∃ w v : List ℕ,
    IsDigits4 w ∧ IsDigits4 v ∧
    StartA4 w ∧ StartB4 v ∧
    (wordMat w).det = 1 ∧ (wordMat v).det = 1 ∧
    (wordMat w).a = (q : ℤ) ∧ (wordMat v).a = (q : ℤ) ∧
    2 * (wordMat v).c = 2 * (wordMat w).c + (q : ℤ) ∧
    ((EndA4 w ∧ EndB4 v ∧ 2 * (wordMat v).b = 2 * (wordMat w).b + (q : ℤ)) ∨
     (EndB4 w ∧ EndA4 v ∧ 2 * (wordMat w).b = 2 * (wordMat v).b + (q : ℤ)))

/-! ### Section 3. Bridge from `HalfPair4` to `ZarembaBounded q 4` -/

private theorem getLastD_append_single (u : List ℕ) (k d : ℕ) :
    (u ++ [k]).getLastD d = k := by
  induction u generalizing d with
  | nil => rfl
  | cons a as ih =>
    rw [List.cons_append, List.getLastD_cons]
    exact ih a

private theorem isCanonicalCF_of_digits4_endA4 {w : List ℕ}
    (hd : IsDigits4 w) (he : EndA4 w) : IsCanonicalCF w := by
  rcases he with ⟨init, k, _, hk2, _, rfl⟩
  refine ⟨by simp, fun x hx => (hd x hx).1, ?_⟩
  rw [getLastD_append_single]
  exact hk2

/-- Every denominator admitting a `HalfPair4 q` satisfies Hensley's `4`-Zaremba bound
`ZarembaBounded q 4`. -/
theorem HalfPair4.zarembaBounded {q : ℕ} (hp : HalfPair4 q) : ZarembaBounded q 4 := by
  rcases hp with ⟨_, w, v, hdw, hdv, _, _, _, _, haw, hav, _, hend⟩
  rcases hend with ⟨hew, _, _⟩ | ⟨_, hev, _⟩
  · have hcan : IsCanonicalCF w := isCanonicalCF_of_digits4_endA4 hdw hew
    have hden : cfDen w = q := by
      have h1 : ((cfDen w : ℕ) : ℤ) = (q : ℤ) := (cfDen_coe_of_pos hcan.2.1).trans haw
      exact_mod_cast h1
    exact zarembaBounded_of_canonicalCF hcan hden (fun x hx => (hdw x hx).2)
  · have hcan : IsCanonicalCF v := isCanonicalCF_of_digits4_endA4 hdv hev
    have hden : cfDen v = q := by
      have h1 : ((cfDen v : ℕ) : ℤ) = (q : ℤ) := (cfDen_coe_of_pos hcan.2.1).trans hav
      exact_mod_cast h1
    exact zarembaBounded_of_canonicalCF hcan hden (fun x hx => (hdv x hx).2)

/-! ### Section 4. List Prefix/Suffix Preservation Helpers -/

private theorem isDigits4_append {u v : List ℕ} (hu : IsDigits4 u) (hv : IsDigits4 v) :
    IsDigits4 (u ++ v) := by
  intro x hx
  rcases List.mem_append.mp hx with h1 | h2
  · exact hu x h1
  · exact hv x h2

private theorem isDigits4_reverse {u : List ℕ} (hu : IsDigits4 u) : IsDigits4 u.reverse :=
  fun x hx => hu x (List.mem_reverse.mp hx)

private theorem isDigits4_of_append_left {u v : List ℕ} (h : IsDigits4 (u ++ v)) : IsDigits4 u :=
  fun x hx => h x (List.mem_append_left v hx)

private theorem exists_snoc2_of_two_le_length {l : List ℕ} (hl : 2 ≤ l.length) :
    ∃ mid : List ℕ, ∃ x y : ℕ, l = mid ++ [x, y] := by
  have hrev : 2 ≤ l.reverse.length := by simpa using hl
  match hr : l.reverse with
  | [] => simp [hr] at hrev
  | [_] => simp [hr] at hrev
  | y :: x :: midRev =>
    refine ⟨midRev.reverse, x, y, ?_⟩
    have h1 := congrArg List.reverse hr
    simpa [List.reverse_cons, List.append_assoc] using h1

private theorem append_singleton_inj {u₁ u₂ : List ℕ} {x₁ x₂ : ℕ}
    (h : u₁ ++ [x₁] = u₂ ++ [x₂]) : u₁ = u₂ ∧ x₁ = x₂ := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.cons.injEq] at hrev
  exact ⟨by simpa using congrArg List.reverse hrev.2, hrev.1⟩

private theorem append_pair_inj {u₁ u₂ : List ℕ} {a₁ b₁ a₂ b₂ : ℕ}
    (h : u₁ ++ [a₁, b₁] = u₂ ++ [a₂, b₂]) : u₁ = u₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 : (u₁ ++ [a₁]) ++ [b₁] = (u₂ ++ [a₂]) ++ [b₂] := by simp [List.append_assoc, h]
  have ⟨hinit, hb⟩ := append_singleton_inj h1
  have ⟨hu, ha⟩ := append_singleton_inj hinit
  exact ⟨hu, ha, hb⟩

private theorem startA4_append {w : List ℕ} (hw : StartA4 w) (s : List ℕ) : StartA4 (w ++ s) := by
  rcases hw with ⟨a₁, a₂, rest, ha1, ha4, hlen, rfl⟩
  exact ⟨a₁, a₂, rest ++ s, ha1, ha4, by simp; omega, by simp [List.cons_append]⟩

private theorem startB4_append {v : List ℕ} (hv : StartB4 v) (s : List ℕ) : StartB4 (v ++ s) := by
  rcases hv with ⟨c, rest, hc1, hc3, hlen, rfl⟩
  exact ⟨c, rest ++ s, hc1, hc3, by simp; omega, by simp [List.cons_append]⟩

private theorem startA4_chop1_append {w upref s : List ℕ} {last : ℕ}
    (hw : StartA4 w) (heq : w = upref ++ [last]) (hs : 2 ≤ s.length) :
    StartA4 (upref ++ s) := by
  rcases hw with ⟨a₁, a₂, rest, ha1, ha4, hlen, rfl⟩
  obtain ⟨mid, x, y, rfl⟩ := exists_snoc2_of_two_le_length hlen
  have hsplit : (a₁ :: a₂ :: (mid ++ [x])) ++ [y] = upref ++ [last] := by
    simpa [List.append_assoc] using heq
  have ⟨hup, _⟩ := append_singleton_inj hsplit
  rw [← hup]
  exact ⟨a₁, a₂, (mid ++ [x]) ++ s, ha1, ha4, by simp; omega, by simp [List.cons_append]⟩

private theorem startB4_chop1_append {v upref s : List ℕ} {last : ℕ}
    (hv : StartB4 v) (heq : v = upref ++ [last]) (hs : 2 ≤ s.length) :
    StartB4 (upref ++ s) := by
  rcases hv with ⟨c, rest, hc1, hc3, hlen, rfl⟩
  obtain ⟨mid, x, y, rfl⟩ := exists_snoc2_of_two_le_length hlen
  have hsplit : (1 :: c :: (mid ++ [x])) ++ [y] = upref ++ [last] := by
    simpa [List.append_assoc] using heq
  have ⟨hup, _⟩ := append_singleton_inj hsplit
  rw [← hup]
  exact ⟨c, (mid ++ [x]) ++ s, hc1, hc3, by simp; omega, by simp [List.cons_append]⟩

private theorem endA4_of_startA4_chop1 {r rinit pref : List ℕ} {k : ℕ}
    (hr : StartA4 r) (heq : r = rinit ++ [k]) (hp : 2 ≤ pref.length) :
    EndA4 (pref ++ rinit.reverse) := by
  rcases hr with ⟨a₁, a₂, rest, ha1, ha4, hlen, rfl⟩
  obtain ⟨mid, x, y, rfl⟩ := exists_snoc2_of_two_le_length hlen
  have hsplit : (a₁ :: a₂ :: (mid ++ [x])) ++ [y] = rinit ++ [k] := by
    simpa [List.append_assoc] using heq
  have ⟨hri, _⟩ := append_singleton_inj hsplit
  rw [← hri]
  refine ⟨pref ++ (a₂ :: (mid ++ [x])).reverse, a₁, ?_, ha1, ha4, ?_⟩
  · simp; omega
  · simp [List.reverse_cons, List.append_assoc]

private theorem endA4_of_startA4_chop2 {r rinit pref : List ℕ} {c : ℕ}
    (hr : StartA4 r) (heq : r = rinit ++ [c, 1]) (hp : 2 ≤ pref.length) :
    EndA4 (pref ++ rinit.reverse) := by
  rcases hr with ⟨a₁, a₂, rest, ha1, ha4, hlen, rfl⟩
  obtain ⟨mid, x, y, rfl⟩ := exists_snoc2_of_two_le_length hlen
  have hsplit : (a₁ :: a₂ :: mid) ++ [x, y] = rinit ++ [c, 1] := by
    simpa [List.append_assoc] using heq
  have ⟨hri, _, _⟩ := append_pair_inj hsplit
  rw [← hri]
  refine ⟨pref ++ (a₂ :: mid).reverse, a₁, ?_, ha1, ha4, ?_⟩
  · simp; omega
  · simp [List.reverse_cons, List.append_assoc]

private theorem endB4_of_startB4_chop1 {r rinit pref : List ℕ} {k : ℕ}
    (hr : StartB4 r) (heq : r = rinit ++ [k]) (hp : 2 ≤ pref.length) :
    EndB4 (pref ++ rinit.reverse) := by
  rcases hr with ⟨c, rest, hc1, hc3, hlen, rfl⟩
  obtain ⟨mid, x, y, rfl⟩ := exists_snoc2_of_two_le_length hlen
  have hsplit : (1 :: c :: (mid ++ [x])) ++ [y] = rinit ++ [k] := by
    simpa [List.append_assoc] using heq
  have ⟨hri, _⟩ := append_singleton_inj hsplit
  rw [← hri]
  refine ⟨pref ++ (mid ++ [x]).reverse, c, ?_, hc1, hc3, ?_⟩
  · simp; omega
  · simp [List.reverse_cons, List.append_assoc]

private theorem endB4_of_startB4_chop2 {r rinit pref : List ℕ} {c' : ℕ}
    (hr : StartB4 r) (heq : r = rinit ++ [c', 1]) (hp : 2 ≤ pref.length) :
    EndB4 (pref ++ rinit.reverse) := by
  rcases hr with ⟨c, rest, hc1, hc3, hlen, rfl⟩
  obtain ⟨mid, x, y, rfl⟩ := exists_snoc2_of_two_le_length hlen
  have hsplit : (1 :: c :: mid) ++ [x, y] = rinit ++ [c', 1] := by
    simpa [List.append_assoc] using heq
  have ⟨hri, _, _⟩ := append_pair_inj hsplit
  rw [← hri]
  refine ⟨pref ++ mid.reverse, c, ?_, hc1, hc3, ?_⟩
  · simp; omega
  · simp [List.reverse_cons, List.append_assoc]

/-! ### Section 5. `2 × 2` Bridge Matrix & Three Seam Identities -/

private def bridgeMat (z : ℤ) : Mat2 := ⟨z, -1, 1, 0⟩

private def foldMat (X : Mat2) (z : ℤ) (Y : Mat2) : Mat2 :=
  (X.mul (bridgeMat z)).mul Y.transpose

private theorem foldMat_entries (X Y : Mat2) (z : ℤ) :
    (foldMat X z Y).a = z * X.a * Y.a + X.b * Y.a - X.a * Y.b ∧
    (foldMat X z Y).b = z * X.a * Y.c + X.b * Y.c - X.a * Y.d ∧
    (foldMat X z Y).c = z * X.c * Y.a + X.d * Y.a - X.c * Y.b ∧
    (foldMat X z Y).det = X.det * Y.det := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [foldMat, bridgeMat, Mat2.mul, Mat2.transpose]; ring
  · simp [foldMat, bridgeMat, Mat2.mul, Mat2.transpose]; ring
  · simp [foldMat, bridgeMat, Mat2.mul, Mat2.transpose]; ring
  · simp [foldMat, bridgeMat, Mat2.mul, Mat2.transpose, Mat2.det]; ring

private theorem seam_ge_two_endA (z k : ℤ) :
    (elemMat (z - 1)).mul ((elemMat 1).mul (elemMat (k - 1))) =
      (bridgeMat z).mul (elemMat k) := by
  ext; all_goals (simp [elemMat, bridgeMat, Mat2.mul]; try ring)

private theorem seam_ge_two_endB (z c : ℤ) :
    (elemMat (z - 1)).mul (elemMat (c + 1)) =
      (bridgeMat z).mul ((elemMat 1).mul (elemMat c)) := by
  ext; all_goals (simp [elemMat, bridgeMat, Mat2.mul]; try ring)

private theorem seam_one_endB_endA (k : ℤ) :
    (elemMat 2).mul (elemMat (k - 1)) =
      (elemMat 1).mul ((bridgeMat 1).mul (elemMat k)) := by
  ext; all_goals (simp [elemMat, bridgeMat, Mat2.mul]; try ring)

private theorem exists_word_fold_ge_two {u r : List ℕ} {z : ℕ}
    (hz2 : 2 ≤ z) (hz5 : z ≤ 5)
    (hdu : IsDigits4 u) (hdr : IsDigits4 r)
    (her : EndA4 r ∨ EndB4 r) :
    ∃ w' : List ℕ,
      IsDigits4 w' ∧
      wordMat w' = foldMat (wordMat u) (z : ℤ) (wordMat r) ∧
      (StartA4 u → StartA4 w') ∧
      (StartB4 u → StartB4 w') ∧
      (StartA4 r → EndA4 w') ∧
      (StartB4 r → EndB4 w') := by
  rcases her with ⟨rinit, k, _, hk2, hk4, rfl⟩ | ⟨rinit, c, _, hc1, hc3, rfl⟩
  · refine ⟨u ++ [z - 1, 1, k - 1] ++ rinit.reverse, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine isDigits4_append (isDigits4_append hdu ?_)
        (isDigits4_reverse (isDigits4_of_append_left hdr))
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
    · have hcz : ((z - 1 : ℕ) : ℤ) = (z : ℤ) - 1 := by omega
      have hck : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      simp only [foldMat, wordMat_append, wordMat_cons, wordMat_nil, Mat2.mul_one,
        wordMat_reverse, Mat2.transpose_mul, elemMat_transpose]
      rw [hcz, show ((1 : ℕ) : ℤ) = 1 from rfl, hck, seam_ge_two_endA (z : ℤ) (k : ℤ)]
      simp [Mat2.mul_assoc]
    · intro hsu; rw [List.append_assoc]; exact startA4_append hsu _
    · intro hsu; rw [List.append_assoc]; exact startB4_append hsu _
    · intro hsr; exact endA4_of_startA4_chop1 hsr rfl (by simp)
    · intro hsr; exact endB4_of_startB4_chop1 hsr rfl (by simp)
  · refine ⟨u ++ [z - 1, c + 1] ++ rinit.reverse, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine isDigits4_append (isDigits4_append hdu ?_)
        (isDigits4_reverse (isDigits4_of_append_left hdr))
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · have hcz : ((z - 1 : ℕ) : ℤ) = (z : ℤ) - 1 := by omega
      have hcc : ((c + 1 : ℕ) : ℤ) = (c : ℤ) + 1 := by push_cast; ring
      simp only [foldMat, wordMat_append, wordMat_cons, wordMat_nil, Mat2.mul_one,
        wordMat_reverse, Mat2.transpose_mul, elemMat_transpose]
      rw [hcz, hcc, show ((1 : ℕ) : ℤ) = 1 from rfl, seam_ge_two_endB (z : ℤ) (c : ℤ)]
      simp [Mat2.mul_assoc]
    · intro hsu; rw [List.append_assoc]; exact startA4_append hsu _
    · intro hsu; rw [List.append_assoc]; exact startB4_append hsu _
    · intro hsr; exact endA4_of_startA4_chop2 hsr rfl (by simp)
    · intro hsr; exact endB4_of_startB4_chop2 hsr rfl (by simp)

private theorem exists_word_fold_one_endB_endA {u r : List ℕ}
    (hdu : IsDigits4 u) (hdr : IsDigits4 r)
    (heu : EndB4 u) (her : EndA4 r) :
    ∃ w' : List ℕ,
      IsDigits4 w' ∧
      wordMat w' = foldMat (wordMat u) 1 (wordMat r) ∧
      (StartA4 u → StartA4 w') ∧
      (StartB4 u → StartB4 w') ∧
      (StartA4 r → EndA4 w') ∧
      (StartB4 r → EndB4 w') := by
  rcases heu with ⟨uinit, c, _, hc1, hc3, rfl⟩
  rcases her with ⟨rinit, k, _, hk2, hk4, rfl⟩
  refine ⟨(uinit ++ [c]) ++ [2, k - 1] ++ rinit.reverse, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hduc : IsDigits4 (uinit ++ [c]) := by
      have h1 : (uinit ++ [c]) ++ [1] = uinit ++ [c, 1] := by simp [List.append_assoc]
      exact isDigits4_of_append_left (by simpa [h1] using hdu)
    refine isDigits4_append (isDigits4_append hduc ?_)
      (isDigits4_reverse (isDigits4_of_append_left hdr))
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  · have hck : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have hu_mat : wordMat (uinit ++ [c, 1]) =
        (wordMat (uinit ++ [c])).mul (elemMat 1) := by
      have h1 : uinit ++ [c, 1] = (uinit ++ [c]) ++ [1] := by simp [List.append_assoc]
      rw [h1, wordMat_append]
      simp
    rw [foldMat, hu_mat]
    simp only [wordMat_append, wordMat_cons, wordMat_nil, Mat2.mul_one,
      wordMat_reverse, Mat2.transpose_mul, elemMat_transpose]
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl, hck, seam_one_endB_endA (k : ℤ)]
    simp [Mat2.mul_assoc]
  · intro hsu
    rw [List.append_assoc]
    have h1 : uinit ++ [c, 1] = (uinit ++ [c]) ++ [1] := by simp [List.append_assoc]
    exact startA4_chop1_append hsu h1 (by simp)
  · intro hsu
    rw [List.append_assoc]
    have h1 : uinit ++ [c, 1] = (uinit ++ [c]) ++ [1] := by simp [List.append_assoc]
    exact startB4_chop1_append hsu h1 (by simp)
  · intro hsr; exact endA4_of_startA4_chop1 hsr rfl (by simp)
  · intro hsr; exact endB4_of_startB4_chop1 hsr rfl (by simp)

private theorem exists_word_fold_dispatch {u r : List ℕ} {z : ℕ}
    (hz1 : 1 ≤ z) (hz5 : z ≤ 5)
    (hdu : IsDigits4 u) (hdr : IsDigits4 r)
    (her : EndA4 r ∨ EndB4 r)
    (hone : z = 1 → EndB4 u ∧ EndA4 r) :
    ∃ w' : List ℕ,
      IsDigits4 w' ∧
      wordMat w' = foldMat (wordMat u) (z : ℤ) (wordMat r) ∧
      (StartA4 u → StartA4 w') ∧
      (StartB4 u → StartB4 w') ∧
      (StartA4 r → EndA4 w') ∧
      (StartB4 r → EndB4 w') := by
  by_cases hz : z = 1
  · subst hz
    have ⟨heu, herA⟩ := hone rfl
    exact exists_word_fold_one_endB_endA hdu hdr heu herA
  · exact exists_word_fold_ge_two (by omega) hz5 hdu hdr her

/-! ### Section 6. Integer (`2..5`) and Half-Integer (`3/2..9/2`) Closure of `HalfPair4` -/

/-- **Integer quadratic closure of `HalfPair4`**: for every `z ∈ {2, 3, 4, 5}`,
`HalfPair4 q → HalfPair4 (z * q ^ 2)`. -/
theorem HalfPair4.mul_int {q : ℕ} (hp : HalfPair4 q) (z : ℕ) (hz2 : 2 ≤ z) (hz5 : z ≤ 5) :
    HalfPair4 (z * q ^ 2) := by
  rcases hp with ⟨hq1, w, v, hdw, hdv, hsw, hsv, hdetw, hdetv, haw, hav, hca, hend⟩
  have hew : EndA4 w ∨ EndB4 w := hend.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hev : EndA4 v ∨ EndB4 v := hend.elim (fun h => Or.inr h.2.1) (fun h => Or.inl h.2.1)
  obtain ⟨w', hdw', hmw', hsw', _, hew', _⟩ :=
    exists_word_fold_ge_two hz2 hz5 hdw hdw hew
  obtain ⟨v', hdv', hmv', _, hsv', _, hev'⟩ :=
    exists_word_fold_ge_two hz2 hz5 hdv hdv hev
  obtain ⟨fw_a, fw_b, fw_c, fw_d⟩ := foldMat_entries (wordMat w) (wordMat w) (z : ℤ)
  obtain ⟨fv_a, fv_b, fv_c, fv_d⟩ := foldMat_entries (wordMat v) (wordMat v) (z : ℤ)
  have hdw_eq := hdetw
  have hdv_eq := hdetv
  simp only [Mat2.det] at hdw_eq hdv_eq
  refine ⟨by nlinarith, w', v', hdw', hdv', hsw' hsw, hsv' hsv, ?_, ?_, ?_, ?_, ?_,
    Or.inl ⟨hew' hsw, hev' hsv, ?_⟩⟩
  · rw [hmw', fw_d, hdetw]; ring
  · rw [hmv', fv_d, hdetv]; ring
  · rw [hmw', fw_a, haw]; push_cast; ring
  · rw [hmv', fv_a, hav]; push_cast; ring
  · rw [hmw', hmv', fw_c, fv_c]
    rw [haw] at hdw_eq ⊢
    rw [hav] at hdv_eq ⊢
    push_cast
    linear_combination (z : ℤ) * (q : ℤ) * hca + 2 * hdv_eq - 2 * hdw_eq
  · rw [hmw', hmv', fw_b, fv_b]
    rw [haw] at hdw_eq ⊢
    rw [hav] at hdv_eq ⊢
    push_cast
    linear_combination (z : ℤ) * (q : ℤ) * hca - 2 * hdv_eq + 2 * hdw_eq

/-- **Half-integer quadratic closure of `HalfPair4`**: for every `m ∈ {2, 3, 4, 5}` (corresponding
to multipliers `(2 m - 1) / 2 ∈ {3/2, 5/2, 7/2, 9/2}`) and every `Q : ℕ` satisfying
`2 * Q = (2 * m - 1) * q ^ 2`, `HalfPair4 q → HalfPair4 Q`. -/
theorem HalfPair4.mul_half {q Q : ℕ} (hp : HalfPair4 q) (m : ℕ) (hm2 : 2 ≤ m) (hm5 : m ≤ 5)
    (hQ : 2 * Q = (2 * m - 1) * q ^ 2) : HalfPair4 Q := by
  have hQ1 : 1 ≤ Q := by
    have hpos : 2 ≤ (2 * m - 1) * q ^ 2 := by
      have hm_odd : 3 ≤ 2 * m - 1 := by omega
      have hq_sq : 1 ≤ q ^ 2 := by nlinarith [hp.1]
      nlinarith
    omega
  rcases hp with ⟨hq1, w, v, hdw, hdv, hsw, hsv, hdetw, hdetv, haw, hav, hca, hend⟩
  have hQz : 2 * (Q : ℤ) = (2 * (m : ℤ) - 1) * (q : ℤ) ^ 2 := by
    have hm_sub : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by omega
    have hcast : ((2 * Q : ℕ) : ℤ) = (((2 * m - 1) * q ^ 2 : ℕ) : ℤ) := by exact_mod_cast hQ
    simpa [hm_sub] using hcast
  have hdw_eq := hdetw
  have hdv_eq := hdetv
  simp only [Mat2.det] at hdw_eq hdv_eq
  rcases hend with ⟨hewA, hevB, hbv⟩ | ⟨hewB, hevA, hbw⟩
  · -- `+` branch: `x = m`, `y = m - 1`
    obtain ⟨w', hdw', hmw', hsw', _, _, hew'⟩ :=
      exists_word_fold_ge_two hm2 hm5 hdw hdv (Or.inr hevB)
    obtain ⟨v', hdv', hmv', _, hsv', hev', _⟩ :=
      exists_word_fold_dispatch (z := m - 1) (by omega) (by omega) hdv hdw (Or.inl hewA)
        (fun _ => ⟨hevB, hewA⟩)
    obtain ⟨fw_a, fw_b, fw_c, fw_d⟩ := foldMat_entries (wordMat w) (wordMat v) (m : ℤ)
    obtain ⟨fv_a, fv_b, fv_c, fv_d⟩ :=
      foldMat_entries (wordMat v) (wordMat w) (((m - 1 : ℕ) : ℤ))
    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    refine ⟨hQ1, w', v', hdw', hdv', hsw' hsw, hsv' hsv, ?_, ?_, ?_, ?_, ?_,
      Or.inr ⟨hew' hsv, hev' hsw, ?_⟩⟩
    · rw [hmw', fw_d, hdetw, hdetv]; ring
    · rw [hmv', fv_d, hdetv, hdetw]; ring
    · rw [hmw', fw_a, haw, hav]
      have : 2 * ((m : ℤ) * (q : ℤ) * (q : ℤ) + (wordMat w).b * (q : ℤ) -
          (q : ℤ) * (wordMat v).b) = 2 * (Q : ℤ) := by
        linear_combination -(q : ℤ) * hbv - hQz
      linarith
    · rw [hmv', fv_a, hm1, haw, hav]
      have : 2 * (((m : ℤ) - 1) * (q : ℤ) * (q : ℤ) + (wordMat v).b * (q : ℤ) -
          (q : ℤ) * (wordMat w).b) = 2 * (Q : ℤ) := by
        linear_combination (q : ℤ) * hbv - hQz
      linarith
    · rw [hmw', hmv', fw_c, fv_c, hm1]
      rw [haw] at hdw_eq ⊢
      rw [hav] at hdv_eq ⊢
      have : 2 * (2 * (((m : ℤ) - 1) * (wordMat v).c * (q : ℤ) + (wordMat v).d * (q : ℤ) -
          (wordMat v).c * (wordMat w).b)) =
          2 * (2 * ((m : ℤ) * (wordMat w).c * (q : ℤ) + (wordMat w).d * (q : ℤ) -
            (wordMat w).c * (wordMat v).b) + (Q : ℤ)) := by
        linear_combination 4 * hdv_eq - 4 * hdw_eq + 2 * (wordMat v).c * hbv +
          2 * (wordMat w).c * hbv + (2 * (m : ℤ) - 1) * (q : ℤ) * hca - hQz
      linarith
    · rw [hmw', hmv', fw_b, fv_b, hm1]
      rw [haw] at hdw_eq ⊢
      rw [hav] at hdv_eq ⊢
      have : 2 * (2 * ((m : ℤ) * (q : ℤ) * (wordMat v).c + (wordMat w).b * (wordMat v).c -
          (q : ℤ) * (wordMat v).d)) =
          2 * (2 * (((m : ℤ) - 1) * (q : ℤ) * (wordMat w).c + (wordMat v).b * (wordMat w).c -
            (q : ℤ) * (wordMat w).d) + (Q : ℤ)) := by
        linear_combination -4 * hdv_eq + 4 * hdw_eq - 2 * (wordMat v).c * hbv -
          2 * (wordMat w).c * hbv + (2 * (m : ℤ) - 1) * (q : ℤ) * hca - hQz
      linarith
  · -- `-` branch: `x = m - 1`, `y = m`
    obtain ⟨w', hdw', hmw', hsw', _, _, hew'⟩ :=
      exists_word_fold_dispatch (z := m - 1) (by omega) (by omega) hdw hdv (Or.inl hevA)
        (fun _ => ⟨hewB, hevA⟩)
    obtain ⟨v', hdv', hmv', _, hsv', hev', _⟩ :=
      exists_word_fold_ge_two hm2 hm5 hdv hdw (Or.inr hewB)
    obtain ⟨fw_a, fw_b, fw_c, fw_d⟩ :=
      foldMat_entries (wordMat w) (wordMat v) (((m - 1 : ℕ) : ℤ))
    obtain ⟨fv_a, fv_b, fv_c, fv_d⟩ := foldMat_entries (wordMat v) (wordMat w) (m : ℤ)
    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    refine ⟨hQ1, w', v', hdw', hdv', hsw' hsw, hsv' hsv, ?_, ?_, ?_, ?_, ?_,
      Or.inr ⟨hew' hsv, hev' hsw, ?_⟩⟩
    · rw [hmw', fw_d, hdetw, hdetv]; ring
    · rw [hmv', fv_d, hdetv, hdetw]; ring
    · rw [hmw', fw_a, hm1, haw, hav]
      have : 2 * (((m : ℤ) - 1) * (q : ℤ) * (q : ℤ) + (wordMat w).b * (q : ℤ) -
          (q : ℤ) * (wordMat v).b) = 2 * (Q : ℤ) := by
        linear_combination (q : ℤ) * hbw - hQz
      linarith
    · rw [hmv', fv_a, haw, hav]
      have : 2 * ((m : ℤ) * (q : ℤ) * (q : ℤ) + (wordMat v).b * (q : ℤ) -
          (q : ℤ) * (wordMat w).b) = 2 * (Q : ℤ) := by
        linear_combination -(q : ℤ) * hbw - hQz
      linarith
    · rw [hmw', hmv', fw_c, fv_c, hm1]
      rw [haw] at hdw_eq ⊢
      rw [hav] at hdv_eq ⊢
      have : 2 * (2 * ((m : ℤ) * (wordMat v).c * (q : ℤ) + (wordMat v).d * (q : ℤ) -
          (wordMat v).c * (wordMat w).b)) =
          2 * (2 * (((m : ℤ) - 1) * (wordMat w).c * (q : ℤ) + (wordMat w).d * (q : ℤ) -
            (wordMat w).c * (wordMat v).b) + (Q : ℤ)) := by
        linear_combination 4 * hdv_eq - 4 * hdw_eq - 2 * (wordMat v).c * hbw -
          2 * (wordMat w).c * hbw + (2 * (m : ℤ) - 1) * (q : ℤ) * hca - hQz
      linarith
    · rw [hmw', hmv', fw_b, fv_b, hm1]
      rw [haw] at hdw_eq ⊢
      rw [hav] at hdv_eq ⊢
      have : 2 * (2 * (((m : ℤ) - 1) * (q : ℤ) * (wordMat v).c + (wordMat w).b * (wordMat v).c -
          (q : ℤ) * (wordMat v).d)) =
          2 * (2 * ((m : ℤ) * (q : ℤ) * (wordMat w).c + (wordMat v).b * (wordMat w).c -
            (q : ℤ) * (wordMat w).d) + (Q : ℤ)) := by
        linear_combination -4 * hdv_eq + 4 * hdw_eq + 2 * (wordMat v).c * hbw +
          2 * (wordMat w).c * hbw + (2 * (m : ℤ) - 1) * (q : ℤ) * hca - hQz
      linarith

/-! ### Section 7. Kernel-Accelerated `Bool` Certificate Checkers -/

def checkDigits4 (w : List ℕ) : Bool :=
  w.all (fun x => decide (1 ≤ x ∧ x ≤ 4))

def checkStartA4 : List ℕ → Bool
  | a₁ :: _ :: rest => decide (2 ≤ a₁ ∧ a₁ ≤ 4 ∧ 2 ≤ rest.length)
  | _ => false

def checkStartB4 : List ℕ → Bool
  | 1 :: c :: rest => decide (1 ≤ c ∧ c ≤ 3 ∧ 2 ≤ rest.length)
  | _ => false

def checkEndA4 (w : List ℕ) : Bool :=
  match w.reverse with
  | k :: initRev => decide (3 ≤ initRev.length ∧ 2 ≤ k ∧ k ≤ 4)
  | [] => false

def checkEndB4 (w : List ℕ) : Bool :=
  match w.reverse with
  | 1 :: c :: initRev => decide (2 ≤ initRev.length ∧ 1 ≤ c ∧ c ≤ 3)
  | _ => false

/-- Pure `ℕ` kernel certificate checker for `HalfPair4 q`. -/
def checkHalfPair4 (q : ℕ) (w v : List ℕ) : Bool :=
  let Mw := wordMatNat w
  let Mv := wordMatNat v
  decide (1 ≤ q) &&
  checkDigits4 w && checkDigits4 v &&
  checkStartA4 w && checkStartB4 v &&
  (Mw.a == q) && (Mv.a == q) &&
  (Mw.a * Mw.d == Mw.b * Mw.c + 1) &&
  (Mv.a * Mv.d == Mv.b * Mv.c + 1) &&
  (2 * Mv.c == 2 * Mw.c + q) &&
  ((checkEndA4 w && checkEndB4 v && (2 * Mv.b == 2 * Mw.b + q)) ||
   (checkEndB4 w && checkEndA4 v && (2 * Mw.b == 2 * Mv.b + q)))

private theorem isDigits4_of_check {w : List ℕ} (h : checkDigits4 w = true) : IsDigits4 w := by
  intro x hx
  have h1 := List.all_eq_true.mp h x hx
  exact of_decide_eq_true h1

private theorem startA4_of_check {w : List ℕ} (h : checkStartA4 w = true) : StartA4 w := by
  match w with
  | [] => simp [checkStartA4] at h
  | [_] => simp [checkStartA4] at h
  | a₁ :: a₂ :: rest =>
    have ⟨ha1, ha4, hlen⟩ := of_decide_eq_true h
    exact ⟨a₁, a₂, rest, ha1, ha4, hlen, rfl⟩

private theorem startB4_of_check {v : List ℕ} (h : checkStartB4 v = true) : StartB4 v := by
  match v with
  | [] => simp [checkStartB4] at h
  | [_] => simp [checkStartB4] at h
  | a₁ :: c :: rest =>
    cases a₁ with
    | zero => simp [checkStartB4] at h
    | succ n =>
      cases n with
      | zero =>
        have ⟨hc1, hc3, hlen⟩ := of_decide_eq_true h
        exact ⟨c, rest, hc1, hc3, hlen, rfl⟩
      | succ _ => simp [checkStartB4] at h

private theorem endA4_of_check {w : List ℕ} (h : checkEndA4 w = true) : EndA4 w := by
  unfold checkEndA4 at h
  match hr : w.reverse with
  | [] => simp [hr] at h
  | k :: initRev =>
    simp only [hr] at h
    have ⟨hlen, hk2, hk4⟩ := of_decide_eq_true h
    refine ⟨initRev.reverse, k, by simpa using hlen, hk2, hk4, ?_⟩
    have h1 := congrArg List.reverse hr
    simpa using h1

private theorem endB4_of_check {w : List ℕ} (h : checkEndB4 w = true) : EndB4 w := by
  unfold checkEndB4 at h
  match hr : w.reverse with
  | [] => simp [hr] at h
  | [x] =>
    cases x with
    | zero => simp [hr] at h
    | succ n => cases n <;> simp [hr] at h
  | x :: c :: initRev =>
    cases x with
    | zero => simp [hr] at h
    | succ n =>
      cases n with
      | zero =>
        simp only [hr] at h
        have ⟨hlen, hc1, hc3⟩ := of_decide_eq_true h
        refine ⟨initRev.reverse, c, by simpa using hlen, hc1, hc3, ?_⟩
        have h1 := congrArg List.reverse hr
        simpa [List.reverse_cons, List.append_assoc] using h1
      | succ _ => simp [hr] at h

/-- Soundness of `checkHalfPair4`: kernel evaluation `checkHalfPair4 q w v = true` certifies
`HalfPair4 q`. -/
theorem halfPair4_of_check {q : ℕ} {w v : List ℕ} (h : checkHalfPair4 q w v = true) :
    HalfPair4 q := by
  unfold checkHalfPair4 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq1, hdw⟩, hdv⟩, hsw⟩, hsv⟩, haw⟩, hav⟩, hdetw⟩, hdetv⟩, hca⟩, hend⟩
  have hmw := wordMatNat_toMat2 w
  have hmv := wordMatNat_toMat2 v
  have haw_z : (wordMat w).a = (q : ℤ) := by
    rw [← hmw]; simp [NatMat2.toMat2, haw]
  have hav_z : (wordMat v).a = (q : ℤ) := by
    rw [← hmv]; simp [NatMat2.toMat2, hav]
  have hbw_z : (wordMat w).b = ((wordMatNat w).b : ℤ) := by
    rw [← hmw]; rfl
  have hbv_z : (wordMat v).b = ((wordMatNat v).b : ℤ) := by
    rw [← hmv]; rfl
  have hcw_z : (wordMat w).c = ((wordMatNat w).c : ℤ) := by
    rw [← hmw]; rfl
  have hcv_z : (wordMat v).c = ((wordMatNat v).c : ℤ) := by
    rw [← hmv]; rfl
  have hdetw_z : (wordMat w).det = 1 := by
    rw [← hmw]
    simp only [NatMat2.toMat2, Mat2.det]
    have hz : ((wordMatNat w).a : ℤ) * ((wordMatNat w).d : ℤ) =
        ((wordMatNat w).b : ℤ) * ((wordMatNat w).c : ℤ) + 1 := by exact_mod_cast hdetw
    linarith
  have hdetv_z : (wordMat v).det = 1 := by
    rw [← hmv]
    simp only [NatMat2.toMat2, Mat2.det]
    have hz : ((wordMatNat v).a : ℤ) * ((wordMatNat v).d : ℤ) =
        ((wordMatNat v).b : ℤ) * ((wordMatNat v).c : ℤ) + 1 := by exact_mod_cast hdetv
    linarith
  have hca_z : 2 * (wordMat v).c = 2 * (wordMat w).c + (q : ℤ) := by
    rw [hcv_z, hcw_z]
    exact_mod_cast hca
  refine ⟨hq1, w, v, isDigits4_of_check hdw, isDigits4_of_check hdv,
    startA4_of_check hsw, startB4_of_check hsv, hdetw_z, hdetv_z, haw_z, hav_z, hca_z, ?_⟩
  rcases hend with ⟨⟨hew, hev⟩, hbv⟩ | ⟨⟨hew, hev⟩, hbw⟩
  · refine Or.inl ⟨endA4_of_check hew, endB4_of_check hev, ?_⟩
    rw [hbv_z, hbw_z]
    exact_mod_cast hbv
  · refine Or.inr ⟨endB4_of_check hew, endA4_of_check hev, ?_⟩
    rw [hbw_z, hbv_z]
    exact_mod_cast hbw

/-- Pure `ℕ` kernel certificate checker for a single canonical bound-`4` continued-fraction word. -/
def checkSingle4 (q : ℕ) (w : List ℕ) : Bool :=
  !w.isEmpty &&
  checkDigits4 w &&
  decide (2 ≤ w.getLastD 0) &&
  ((wordMatNat w).a == q)

/-- Soundness of `checkSingle4`: `checkSingle4 q w = true` certifies `ZarembaBounded q 4`. -/
theorem zarembaBounded_of_checkSingle4 {q : ℕ} {w : List ℕ} (h : checkSingle4 q w = true) :
    ZarembaBounded q 4 := by
  unfold checkSingle4 at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hne, hdw⟩, hlast⟩, ha⟩
  have hd : IsDigits4 w := isDigits4_of_check hdw
  have hcan : IsCanonicalCF w := ⟨hne, fun x hx => (hd x hx).1, hlast⟩
  have hden : cfDen w = q := by
    have hmw := wordMatNat_toMat2 w
    have ha_z : (wordMat w).a = (q : ℤ) := by rw [← hmw]; simp [NatMat2.toMat2, ha]
    have h1 : ((cfDen w : ℕ) : ℤ) = (q : ℤ) := (cfDen_coe_of_pos hcan.2.1).trans ha_z
    exact_mod_cast h1
  exact zarembaBounded_of_canonicalCF hcan hden (fun x hx => (hd x hx).2)

/-! ### Section 8. Three Parametrized Dyadic Shell-Induction Engines -/

private theorem pow_two_mul (x n : ℕ) : x ^ (2 * n) = (x ^ n) ^ 2 := by
  rw [mul_comm, pow_mul]

/-- `3`-shift bundle `{p · (2p)^{k-1}, (2p)^k, 2 · (2p)^k}` for `(2 p)^k` (`p ∈ {3, 5}`). -/
def TwoOddState (p k : ℕ) : Prop :=
  HalfPair4 (p * (2 * p) ^ (k - 1)) ∧
  HalfPair4 ((2 * p) ^ k) ∧
  HalfPair4 (2 * (2 * p) ^ k)

/-- Step theorem for `TwoOddState`: `TwoOddState p k` propagates to both `2 * k` and `2 * k + 1`
for `p ∈ {3, 5}` (`p = 2 * m - 1` with `m ∈ {2, 3}`). -/
theorem TwoOddState.step {p m k : ℕ} (hk : 1 ≤ k)
    (hp2 : 2 ≤ p) (hp5 : p ≤ 5) (hm2 : 2 ≤ m) (hm5 : m ≤ 5) (hpm : 2 * m - 1 = p)
    (hst : TwoOddState p k) :
    TwoOddState p (2 * k) ∧ TwoOddState p (2 * k + 1) := by
  rcases hst with ⟨hm1, h0, hp1⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have he1 : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
  have ho1 : 2 * (k' + 1) + 1 - 1 = 2 * (k' + 1) := by omega
  have h2k : 2 * (k' + 1) = 2 * k' + 2 := by omega
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [he1]
    have h := hm1.mul_int 2 (by decide) (by decide)
    have heq : 2 * (p * (2 * p) ^ (k' + 1 - 1)) ^ 2 = p * (2 * p) ^ (2 * k' + 1) := by
      simp only [Nat.add_sub_cancel, pow_add, pow_one, pow_two_mul]; ring
    rwa [heq] at h
  · have h := hm1.mul_int 4 (by decide) (by decide)
    have heq : 4 * (p * (2 * p) ^ (k' + 1 - 1)) ^ 2 = (2 * p) ^ (2 * (k' + 1)) := by
      rw [h2k]; simp only [Nat.add_sub_cancel, pow_add, pow_two_mul]; ring
    rwa [heq] at h
  · have h := h0.mul_int 2 (by decide) (by decide)
    have heq : 2 * ((2 * p) ^ (k' + 1)) ^ 2 = 2 * (2 * p) ^ (2 * (k' + 1)) := by
      rw [pow_two_mul]
    rwa [heq] at h
  · rw [ho1]
    have h := h0.mul_int p hp2 hp5
    have heq : p * ((2 * p) ^ (k' + 1)) ^ 2 = p * (2 * p) ^ (2 * (k' + 1)) := by
      rw [pow_two_mul]
    rwa [heq] at h
  · refine hp1.mul_half m hm2 hm5 ?_
    rw [hpm]; simp only [pow_add, pow_one, pow_two_mul]; ring
  · have h := hp1.mul_int p hp2 hp5
    have heq : p * (2 * (2 * p) ^ (k' + 1)) ^ 2 = 2 * (2 * p) ^ (2 * (k' + 1) + 1) := by
      simp only [pow_add, pow_one, pow_two_mul]; ring
    rwa [heq] at h

/-- Dyadic shell induction for `TwoOddState`: if `TwoOddState p k` holds on `[K₀, 2 K₀ - 1]`
(`K₀ ≥ 1`), then `TwoOddState p k` holds for all `k ≥ K₀`. -/
theorem twoOddState_of_shell {p m K₀ : ℕ} (hK : 1 ≤ K₀)
    (hp2 : 2 ≤ p) (hp5 : p ≤ 5) (hm2 : 2 ≤ m) (hm5 : m ≤ 5) (hpm : 2 * m - 1 = p)
    (hshell : ∀ k : ℕ, K₀ ≤ k → k < 2 * K₀ → TwoOddState p k) :
    ∀ k : ℕ, K₀ ≤ k → TwoOddState p k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hlt : n < 2 * K₀
    · exact hshell n hn hlt
    · have hstep := (ih (n / 2) (by omega) (by omega)).step (by omega) hp2 hp5 hm2 hm5 hpm
      by_cases hpar : n % 2 = 0
      · have h2 : 2 * (n / 2) = n := by omega
        simpa [h2] using hstep.1
      · have h2 : 2 * (n / 2) + 1 = n := by omega
        simpa [h2] using hstep.2

/-- `4`-shift bundle `{2p · (4p)^{k-1}, (4p)^k, 2 · (4p)^k, 4 · (4p)^k}` for `(4 p)^k`. -/
def FourOddState (p k : ℕ) : Prop :=
  HalfPair4 (2 * p * (4 * p) ^ (k - 1)) ∧
  HalfPair4 ((4 * p) ^ k) ∧
  HalfPair4 (2 * (4 * p) ^ k) ∧
  HalfPair4 (4 * (4 * p) ^ k)

/-- Step theorem for `FourOddState` (`p ∈ {3, 5}`). -/
theorem FourOddState.step {p m k : ℕ} (hk : 1 ≤ k)
    (hp2 : 2 ≤ p) (hp5 : p ≤ 5) (hm2 : 2 ≤ m) (hm5 : m ≤ 5) (hpm : 2 * m - 1 = p)
    (hst : FourOddState p k) :
    FourOddState p (2 * k) ∧ FourOddState p (2 * k + 1) := by
  rcases hst with ⟨hm1, h0, hp1, hp2s⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have he1 : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
  have ho1 : 2 * (k' + 1) + 1 - 1 = 2 * (k' + 1) := by omega
  have h2k : 2 * (k' + 1) = 2 * k' + 2 := by omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [he1]
    have h := hm1.mul_int 2 (by decide) (by decide)
    have heq : 2 * (2 * p * (4 * p) ^ (k' + 1 - 1)) ^ 2 = 2 * p * (4 * p) ^ (2 * k' + 1) := by
      simp only [Nat.add_sub_cancel, pow_add, pow_one, pow_two_mul]; ring
    rwa [heq] at h
  · have h := hm1.mul_int 4 (by decide) (by decide)
    have heq : 4 * (2 * p * (4 * p) ^ (k' + 1 - 1)) ^ 2 = (4 * p) ^ (2 * (k' + 1)) := by
      rw [h2k]; simp only [Nat.add_sub_cancel, pow_add, pow_two_mul]; ring
    rwa [heq] at h
  · have h := h0.mul_int 2 (by decide) (by decide)
    have heq : 2 * ((4 * p) ^ (k' + 1)) ^ 2 = 2 * (4 * p) ^ (2 * (k' + 1)) := by
      rw [pow_two_mul]
    rwa [heq] at h
  · have h := h0.mul_int 4 (by decide) (by decide)
    have heq : 4 * ((4 * p) ^ (k' + 1)) ^ 2 = 4 * (4 * p) ^ (2 * (k' + 1)) := by
      rw [pow_two_mul]
    rwa [heq] at h
  · rw [ho1]
    refine hp1.mul_half m hm2 hm5 ?_
    rw [hpm, pow_two_mul]; ring
  · have h := hp1.mul_int p hp2 hp5
    have heq : p * (2 * (4 * p) ^ (k' + 1)) ^ 2 = (4 * p) ^ (2 * (k' + 1) + 1) := by
      simp only [pow_add, pow_one, pow_two_mul]; ring
    rwa [heq] at h
  · refine hp2s.mul_half m hm2 hm5 ?_
    rw [hpm]; simp only [pow_add, pow_one, pow_two_mul]; ring
  · have h := hp2s.mul_int p hp2 hp5
    have heq : p * (4 * (4 * p) ^ (k' + 1)) ^ 2 = 4 * (4 * p) ^ (2 * (k' + 1) + 1) := by
      simp only [pow_add, pow_one, pow_two_mul]; ring
    rwa [heq] at h

/-- Dyadic shell induction for `FourOddState`: `[K₀, 2 K₀ - 1]` closes all `k ≥ K₀`. -/
theorem fourOddState_of_shell {p m K₀ : ℕ} (hK : 1 ≤ K₀)
    (hp2 : 2 ≤ p) (hp5 : p ≤ 5) (hm2 : 2 ≤ m) (hm5 : m ≤ 5) (hpm : 2 * m - 1 = p)
    (hshell : ∀ k : ℕ, K₀ ≤ k → k < 2 * K₀ → FourOddState p k) :
    ∀ k : ℕ, K₀ ≤ k → FourOddState p k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hlt : n < 2 * K₀
    · exact hshell n hn hlt
    · have hstep := (ih (n / 2) (by omega) (by omega)).step (by omega) hp2 hp5 hm2 hm5 hpm
      by_cases hpar : n % 2 = 0
      · have h2 : 2 * (n / 2) = n := by omega
        simpa [h2] using hstep.1
      · have h2 : 2 * (n / 2) + 1 = n := by omega
        simpa [h2] using hstep.2

/-- `6`-state bundle for `(2 p²)^k` (`s ∈ {-1, 0, 1}`, `t ∈ {0, 1}`). -/
def TwoSqState (p k : ℕ) : Prop :=
  HalfPair4 (p ^ 2 * (2 * p ^ 2) ^ (k - 1)) ∧
  HalfPair4 ((2 * p ^ 2) ^ k) ∧
  HalfPair4 (2 * (2 * p ^ 2) ^ k) ∧
  HalfPair4 (p ^ 3 * (2 * p ^ 2) ^ (k - 1)) ∧
  HalfPair4 (p * (2 * p ^ 2) ^ k) ∧
  HalfPair4 (2 * p * (2 * p ^ 2) ^ k)

/-- Step theorem for `TwoSqState` (`p ∈ {3, 5}`). -/
theorem TwoSqState.step {p m k : ℕ} (hk : 1 ≤ k)
    (hp2 : 2 ≤ p) (hp5 : p ≤ 5) (hm2 : 2 ≤ m) (hm5 : m ≤ 5) (hpm : 2 * m - 1 = p)
    (hst : TwoSqState p k) :
    TwoSqState p (2 * k) ∧ TwoSqState p (2 * k + 1) := by
  rcases hst with ⟨hm10, h00, hp10, hm11, h01, hp11⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have he1 : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
  have ho1 : 2 * (k' + 1) + 1 - 1 = 2 * (k' + 1) := by omega
  have h2k : 2 * (k' + 1) = 2 * k' + 2 := by omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [he1]
    have h := hm10.mul_int 2 (by decide) (by decide)
    have heq : 2 * (p ^ 2 * (2 * p ^ 2) ^ (k' + 1 - 1)) ^ 2 =
        p ^ 2 * (2 * p ^ 2) ^ (2 * k' + 1) := by
      simp only [Nat.add_sub_cancel, pow_add, pow_one, pow_two_mul]; ring
    rwa [heq] at h
  · have h := hm10.mul_int 4 (by decide) (by decide)
    have heq : 4 * (p ^ 2 * (2 * p ^ 2) ^ (k' + 1 - 1)) ^ 2 = (2 * p ^ 2) ^ (2 * (k' + 1)) := by
      rw [h2k]; simp only [Nat.add_sub_cancel, pow_add, pow_two_mul]; ring
    rwa [heq] at h
  · have h := h00.mul_int 2 (by decide) (by decide)
    have heq : 2 * ((2 * p ^ 2) ^ (k' + 1)) ^ 2 = 2 * (2 * p ^ 2) ^ (2 * (k' + 1)) := by
      rw [pow_two_mul]
    rwa [heq] at h
  · rw [he1]
    refine h00.mul_half m hm2 hm5 ?_
    rw [hpm]
    have hsplit : ((2 * p ^ 2) ^ (k' + 1)) ^ 2 = (2 * p ^ 2) ^ (2 * k' + 2) := by
      rw [← pow_two_mul, h2k]
    rw [hsplit, show 2 * k' + 2 = (2 * k' + 1) + 1 from by omega, pow_add, pow_one]
    ring
  · have h := h00.mul_int p hp2 hp5
    have heq : p * ((2 * p ^ 2) ^ (k' + 1)) ^ 2 = p * (2 * p ^ 2) ^ (2 * (k' + 1)) := by
      rw [pow_two_mul]
    rwa [heq] at h
  · refine hp10.mul_half m hm2 hm5 ?_
    rw [hpm]
    have hsq : (2 * (2 * p ^ 2) ^ (k' + 1)) ^ 2 = 4 * ((2 * p ^ 2) ^ (k' + 1)) ^ 2 := by ring
    rw [hsq, ← pow_two_mul]
    ring
  · rw [ho1]
    have h := hm11.mul_int 4 (by decide) (by decide)
    have heq : 4 * (p ^ 3 * (2 * p ^ 2) ^ (k' + 1 - 1)) ^ 2 =
        p ^ 2 * (2 * p ^ 2) ^ (2 * (k' + 1)) := by
      simp only [Nat.add_sub_cancel]
      have hsplit : (2 * p ^ 2) ^ (2 * (k' + 1)) = ((2 * p ^ 2) ^ k') ^ 2 * (2 * p ^ 2) ^ 2 := by
        rw [h2k, pow_add, pow_two_mul]
      rw [hsplit]; ring
    rwa [heq] at h
  · have h := h01.mul_int 2 (by decide) (by decide)
    have heq : 2 * (p * (2 * p ^ 2) ^ (k' + 1)) ^ 2 = (2 * p ^ 2) ^ (2 * (k' + 1) + 1) := by
      simp only [pow_add, pow_one, pow_two_mul]; ring
    rwa [heq] at h
  · have h := h01.mul_int 4 (by decide) (by decide)
    have heq : 4 * (p * (2 * p ^ 2) ^ (k' + 1)) ^ 2 = 2 * (2 * p ^ 2) ^ (2 * (k' + 1) + 1) := by
      simp only [pow_add, pow_one, pow_two_mul]; ring
    rwa [heq] at h
  · rw [ho1]
    have h := h01.mul_int p hp2 hp5
    have heq : p * (p * (2 * p ^ 2) ^ (k' + 1)) ^ 2 =
        p ^ 3 * (2 * p ^ 2) ^ (2 * (k' + 1)) := by
      rw [pow_two_mul]; ring
    rwa [heq] at h
  · refine hp11.mul_half m hm2 hm5 ?_
    rw [hpm]; simp only [pow_add, pow_one, pow_two_mul]; ring
  · have h := hp11.mul_int p hp2 hp5
    have heq : p * (2 * p * (2 * p ^ 2) ^ (k' + 1)) ^ 2 =
        2 * p * (2 * p ^ 2) ^ (2 * (k' + 1) + 1) := by
      simp only [pow_add, pow_one, pow_two_mul]; ring
    rwa [heq] at h

/-- Dyadic shell induction for `TwoSqState`: `[K₀, 2 K₀ - 1]` closes all `k ≥ K₀`. -/
theorem twoSqState_of_shell {p m K₀ : ℕ} (hK : 1 ≤ K₀)
    (hp2 : 2 ≤ p) (hp5 : p ≤ 5) (hm2 : 2 ≤ m) (hm5 : m ≤ 5) (hpm : 2 * m - 1 = p)
    (hshell : ∀ k : ℕ, K₀ ≤ k → k < 2 * K₀ → TwoSqState p k) :
    ∀ k : ℕ, K₀ ≤ k → TwoSqState p k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hlt : n < 2 * K₀
    · exact hshell n hn hlt
    · have hstep := (ih (n / 2) (by omega) (by omega)).step (by omega) hp2 hp5 hm2 hm5 hpm
      by_cases hpar : n % 2 = 0
      · have h2 : 2 * (n / 2) = n := by omega
        simpa [h2] using hstep.1
      · have h2 : 2 * (n / 2) + 1 = n := by omega
        simpa [h2] using hstep.2

end TruthMines.Results.ZarembaFourPowers
