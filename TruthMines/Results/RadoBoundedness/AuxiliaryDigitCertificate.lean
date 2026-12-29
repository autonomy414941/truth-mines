module

public import TruthMines.Results.RadoBoundedness.AuxiliaryTiles

/-!
# Certificates for first-digit colourings

An `OrbitCert` gives a normalized coefficient pair and either a tile index
or an explicit colouring row with four bits per nonzero residue. The verifier
allows zero in every colour class. By permutation and scaling, one certificate
suffices per projective permutation orbit.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.AuxiliaryDigitCertificate

private def colour (digits n : ℕ) : Fin 11 :=
  ⟨((digits >>> (4*(n-1)))%16)%11, Nat.mod_lt _ (by decide)⟩

private abbrev Safe {p : ℕ} (a b c : ZMod p) := SafeWith 11 a b c

private theorem swapFirst {p : ℕ} {a b c : ZMod p} (h : Safe a b c) : Safe b a c := by
  obtain ⟨f,h⟩ := h
  refine ⟨f,fun i x y z hx hy hz hn e => h i y x z hy hx hz (by tauto) ?_⟩
  linear_combination e

private theorem swapLast {p : ℕ} {a b c : ZMod p} (h : Safe a b c) : Safe a c b := by
  obtain ⟨f,h⟩ := h
  refine ⟨f,fun i x y z hx hy hz hn e => h i x z y hx hz hy (by tauto) ?_⟩
  linear_combination e

private theorem unscale {p : ℕ} {a b c k : ZMod p} (h : Safe (k*a) (k*b) (k*c)) :
    Safe a b c := by
  obtain ⟨f,h⟩ := h
  refine ⟨f,fun i x y z hx hy hz hn e => h i x y z hx hy hz hn ?_⟩
  linear_combination k*e

def matchesOrder (p b c u v w : ℕ) : Bool :=
  (u*b)%p == v%p && (u*c)%p == w%p

private theorem from_order {p b c u v w : ℕ} [NeZero p] (h : matchesOrder p b c u v w=true)
    (H : Safe (u : ZMod p) v w) : Safe (1 : ZMod p) b c := by
  simp only [matchesOrder,Bool.and_eq_true,beq_iff_eq] at h
  have eqn {i j : ℕ} (e : i%p=j%p) : (i : ZMod p)=j :=
    ZMod.val_injective p (by simpa only [ZMod.val_natCast] using e)
  have e := eqn h.1
  have e' := eqn h.2
  push_cast at e e'
  apply unscale (k := (u : ZMod p))
  simpa only [mul_one,e,e'] using H

/-- A certificate for one projective orbit `(1, b, c)`: either a tile index or an explicit colouring row. -/
inductive OrbitCert where
  | tile (b c idx : ℕ)
  | row (b c digits : ℕ)
  deriving Inhabited

def OrbitCert.b : OrbitCert → ℕ
  | .tile b _ _ => b
  | .row b _ _ => b

def OrbitCert.c : OrbitCert → ℕ
  | .tile _ c _ => c
  | .row _ c _ => c

/-- The projective certificates use at most eleven scales per tile. -/
def tileCovers (p : ℕ) : Tile → Bool := checkTile p 11

def colourList (digits : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k + 1, r => (r, (digits % 16) % 11) :: colourList (digits >>> 4) k (r + 1)

private theorem mem_colourList (digits k r n : ℕ) (hn1 : r ≤ n) (hn2 : n < r + k) :
    (n, ((digits >>> (4 * (n - r))) % 16) % 11) ∈ colourList digits k r := by
  induction k generalizing digits r with
  | zero => omega
  | succ k ih =>
    unfold colourList
    by_cases h : n = r
    · subst h; simp
    · right
      have := ih (digits >>> 4) (r + 1) (by omega) (by omega)
      have hsh : (digits >>> 4) >>> (4 * (n - (r + 1))) = digits >>> (4 * (n - r)) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← pow_add]
        congr 2; omega
      rwa [hsh] at this

def fastSafeRow (p b c digits : ℕ) : Bool :=
  let cs := colourList digits (p - 1) 1
  (List.range 11).all fun i =>
    let D := 0 :: (cs.filter fun x => x.2 == i).map Prod.fst
    safeBlockMask p b c D (negMaskOf p D)

private theorem safe_of_fastSafeRow {p b c digits : ℕ} [NeZero p]
    (h : fastSafeRow p b c digits = true) : Safe (1 : ZMod p) b c := by
  let f (x : ZMod p) := colour digits x.val
  refine ⟨f, fun i x y z hx hy hz hn h₀ => ?_⟩
  let cs := colourList digits (p - 1) 1
  let D := 0 :: (cs.filter fun x => x.2 == i.val).map Prod.fst
  have mem {t : ZMod p} (ht : t = 0 ∨ f t = i) : t.val ∈ D := by
    by_cases e : t = 0
    · simp [e, D]
    · right
      have hval : t.val ≠ 0 := by simpa using e
      have hlt : t.val < 1 + (p - 1) := by have := t.val_lt; omega
      have hcol : ((digits >>> (4 * (t.val - 1))) % 16) % 11 = i.val := by
        simpa [f, colour] using congrArg Fin.val (ht.resolve_left e)
      refine List.mem_map.mpr ⟨(t.val, i.val), ?_, rfl⟩
      refine List.mem_filter.mpr ⟨?_, by simp⟩
      rw [← hcol]
      exact mem_colourList digits (p - 1) 1 t.val (by omega) hlt
  simp only [fastSafeRow, List.all_eq_true, List.mem_range] at h
  have hi := h i.val i.isLt
  obtain ⟨hx0, hy0, hz0⟩ := zero_of_mask hi (mem hx) (mem hy) (mem hz)
    (by simpa only [ZMod.natCast_zmod_val, one_mul] using h₀)
  rw [ZMod.natCast_zmod_val] at hx0
  have Y : y = 0 := (ZMod.val_eq_zero y).mp hy0
  have Z : z = 0 := (ZMod.val_eq_zero z).mp hz0
  simp [hx0, Y, Z] at hn

/-- Checks a batch `[lo, hi)` of orbit-certificate chunks against precomputed tile masks. -/
def checkCertChunks (p : ℕ) (tiles : Array Tile) (chunks : Array (Array OrbitCert)) (lo hi : ℕ) : Bool :=
  let tdata := tiles.map fun T => (0 :: T.digits, negMaskOf p (0 :: T.digits))
  (List.range (hi - lo)).all fun j =>
    match chunks[lo + j]? with
    | none => true
    | some chunk =>
      chunk.toList.all fun cert =>
        match cert with
        | .tile b c idx =>
          match tdata[idx]? with
          | none => false
          | some (D, nmask) => safeBlockMask p b c D nmask
        | .row b c digits => fastSafeRow p b c digits

/-- Combines two adjacent verified batches of orbit-certificate chunks. -/
theorem checkCertChunks_append {p : ℕ} {tiles : Array Tile} {chunks : Array (Array OrbitCert)}
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : checkCertChunks p tiles chunks a b = true)
    (h2 : checkCertChunks p tiles chunks b c = true) :
    checkCertChunks p tiles chunks a c = true := by
  simp only [checkCertChunks, List.all_eq_true, List.mem_range] at h1 h2 ⊢
  intro j hj
  by_cases hlt : a + j < b
  · exact h1 j (by omega)
  · have h := h2 (a + j - b) (by omega)
    rwa [show b + (a + j - b) = a + j by omega] at h

private theorem safe_of_checkCertChunks {p : ℕ} (hp : p.Prime)
    {tiles : Array Tile} {chunks : Array (Array OrbitCert)} {ci oi : ℕ}
    (htiles : tiles.toList.all (tileCovers p) = true)
    (hall : checkCertChunks p tiles chunks 0 chunks.size = true)
    (hci : ci < chunks.size) (hoi : oi < chunks[ci].size) :
    Safe (1 : ZMod p) chunks[ci][oi].b chunks[ci][oi].c := by
  let : NeZero p := ⟨hp.ne_zero⟩
  simp only [checkCertChunks, List.all_eq_true, List.mem_range] at hall
  have h1 := hall ci (by omega)
  simp only [Nat.zero_add, getElem?_pos chunks ci hci] at h1
  have h2 := List.all_eq_true.mp h1 chunks[ci][oi] (Array.getElem_mem_toList hoi)
  cases hc : chunks[ci][oi] with
  | tile b c tidx =>
    rw [hc] at h2
    dsimp only at h2
    simp only [OrbitCert.b, OrbitCert.c]
    by_cases ht : tidx < tiles.size
    · have ht' : tidx < (tiles.map fun T => (0 :: T.digits, negMaskOf p (0 :: T.digits))).size := by
        simpa using ht
      rw [getElem?_pos _ tidx ht'] at h2
      simp only [Array.getElem_map] at h2
      have htcov := List.all_eq_true.mp htiles tiles[tidx] (Array.getElem_mem_toList ht)
      exact safe_of_tile hp (by decide : 0 < 11) (covers_of_checkTile hp htcov)
        (avoids_of_mask htcov h2)
    · have ht' : ¬ tidx < (tiles.map fun T => (0 :: T.digits, negMaskOf p (0 :: T.digits))).size := by
        simpa using ht
      rw [getElem?_neg _ tidx ht'] at h2
      exact Bool.noConfusion h2
  | row b c digits =>
    rw [hc] at h2
    simp only [OrbitCert.b, OrbitCert.c]
    exact safe_of_fastSafeRow h2

def matchesPair (p b c u v : ℕ) : Bool :=
  matchesOrder p b c 1 u v || matchesOrder p b c 1 v u ||
  matchesOrder p b c u 1 v || matchesOrder p b c u v 1 ||
  matchesOrder p b c v 1 u || matchesOrder p b c v u 1

private theorem from_pair {p b c u v : ℕ} [NeZero p] (H : Safe (1 : ZMod p) u v)
    (m : matchesPair p b c u v = true) : Safe (1 : ZMod p) b c := by
  simp only [matchesPair, Bool.or_eq_true] at m
  rcases m with (((((m | m) | m) | m) | m) | m)
  · exact from_order m (by simpa using H)
  · exact from_order m (by simpa using swapLast H)
  · exact from_order m (by simpa using swapFirst H)
  · exact from_order m (by simpa using swapLast (swapFirst H))
  · exact from_order m (by simpa using swapFirst (swapLast H))
  · exact from_order m (by simpa using swapFirst (swapLast (swapFirst H)))

def coversRow (p : ℕ) (chunks : Array (Array OrbitCert)) (b : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, c, row =>
    let ok :=
      (b * c * (1 + b) * (1 + c) * (b + c) * (1 + b + c)) % p == 0 ||
        let idx := row % 2048
        match chunks[idx / 64]? with
        | none => false
        | some chunk =>
          match chunk[idx % 64]? with
          | none => false
          | some cert => matchesPair p b c cert.b cert.c
    ok && coversRow p chunks b k (c + 1) (row >>> 11)

private theorem safe_of_coversRow {p : ℕ} [NeZero p] {chunks : Array (Array OrbitCert)}
    (hsafe : ∀ ci (hci : ci < chunks.size) oi (hoi : oi < chunks[ci].size),
      Safe (1 : ZMod p) chunks[ci][oi].b chunks[ci][oi].c)
    {b k c0 row c : ℕ}
    (hcov : coversRow p chunks b k c0 row = true)
    (hc1 : c0 ≤ c) (hc2 : c < c0 + k)
    (hgood : (b * c * (1 + b) * (1 + c) * (b + c) * (1 + b + c)) % p ≠ 0) :
    Safe (1 : ZMod p) b c := by
  induction k generalizing c0 row with
  | zero => omega
  | succ k ih =>
    unfold coversRow at hcov
    simp only [Bool.and_eq_true] at hcov
    by_cases h : c = c0
    · subst h
      have h1 := hcov.1
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      have h2 := h1.resolve_left hgood
      by_cases hci : (row % 2048) / 64 < chunks.size
      · rw [getElem?_pos chunks _ hci] at h2
        dsimp only at h2
        by_cases hoi : (row % 2048) % 64 < chunks[(row % 2048) / 64].size
        · rw [getElem?_pos chunks[(row % 2048) / 64] _ hoi] at h2
          exact from_pair (hsafe _ hci _ hoi) h2
        · rw [getElem?_neg chunks[(row % 2048) / 64] _ hoi] at h2
          exact Bool.noConfusion h2
      · rw [getElem?_neg chunks _ hci] at h2
        exact Bool.noConfusion h2
    · exact ih hcov.2 (by omega) (by omega)

/-- Checks projective orbit coverage for all ordered pairs `(b, c)` with `lo ≤ b < hi` and `b ≤ c < p`. -/
def coversPairsRange (p : ℕ) (chunks : Array (Array OrbitCert)) (hints : Array ℕ) (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun j =>
    let b := lo + j
    coversRow p chunks b (p - b) b (hints[b]?.getD 0)

/-- Combines two adjacent verified ranges of projective orbit coverage. -/
theorem coversPairsRange_append {p : ℕ} {chunks : Array (Array OrbitCert)} {hints : Array ℕ}
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : coversPairsRange p chunks hints a b = true)
    (h2 : coversPairsRange p chunks hints b c = true) :
    coversPairsRange p chunks hints a c = true := by
  simp only [coversPairsRange, List.all_eq_true, List.mem_range] at h1 h2 ⊢
  intro j hj
  by_cases hlt : a + j < b
  · exact h1 j (by omega)
  · have h := h2 (a + j - b) (by omega)
    rwa [show b + (a + j - b) = a + j by omega] at h

/-- Hybrid tile and first-digit colouring certificates prove the auxiliary prime criterion. -/
theorem avoids_of_hybrid {p : ℕ} (hp : p.Prime)
    (tiles : Array Tile) (chunks : Array (Array OrbitCert)) (hints : Array ℕ)
    (htiles : tiles.toList.all (tileCovers p) = true)
    (hcerts : checkCertChunks p tiles chunks 0 chunks.size = true)
    (hcov : coversPairsRange p chunks hints 0 p = true) {a b c : ℤ}
    (good : ¬ (p : ℤ) ∣ a * b * c * (a + b) * (a + c) * (b + c) * (a + b + c)) :
    AvoidsThree a b c 11 := by
  let : Fact p.Prime := ⟨hp⟩
  refine avoids_of_safe hp ?_ good
  have hsafe : ∀ ci (hci : ci < chunks.size) oi (hoi : oi < chunks[ci].size),
      Safe (1 : ZMod p) chunks[ci][oi].b chunks[ci][oi].c :=
    fun _ hci _ hoi => safe_of_checkCertChunks hp htiles hcerts hci hoi
  have hsafePair : ∀ X Y : ZMod p, Good X Y → X.val ≤ Y.val → Safe 1 X Y := by
    intro X Y hg hle
    simp only [coversPairsRange, List.all_eq_true, List.mem_range] at hcov
    have hrow := hcov X.val (by have := X.val_lt; omega)
    simp only [Nat.zero_add] at hrow
    simpa only [ZMod.natCast_zmod_val] using
      safe_of_coversRow hsafe hrow hle (by have := Y.val_lt; omega) (good_mod hg)
  intro B C hBC
  by_cases hle : B.val ≤ C.val
  · exact hsafePair B C hBC hle
  · exact swapLast (hsafePair C B (good_symm hBC) (by omega))

end TruthMines.RadoBoundedness.AuxiliaryDigitCertificate
