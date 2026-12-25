module

public import TruthMines.Results.NoThreeInLine.OddOrderSymmetryObstructions

/-!
# Pure-Kernel Certificate Engine for Strictly Doubly-Orthogonal No-Three-In-Line Witnesses

Provides a reflection-free, pure-kernel Boolean certificate checker `checkStrictDoubleOrthoCert`
using direct primitive `Nat` operations (`Nat.add`, `Nat.mul`, `Nat.ble`, `Nat.beq`) and proves
its soundness theorem `strictDoubleOrtho_of_cert`: whenever `checkStrictDoubleOrthoCert n k pts`
evaluates to `true` (discharged in the kernel via `rfl`), `toGridFinset n pts` is a subset of
`Fin n × Fin n` of exact cardinality `k` satisfying `IsNoThreeInLine` and
`IsStrictlyDoubleOrthoInvariant` (Flammenkamp's symmetry class `ort2` / `+`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.NoThreeInLine

/-- Checks that every coordinate pair `(x, y)` in `pts` satisfies `x < n` and `y < n`. -/
def checkInBounds (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (x, y) :: ps =>
    match Nat.ble (Nat.succ x) n, Nat.ble (Nat.succ y) n with
    | true, true => checkInBounds n ps
    | _, _ => false

/-- Strict lexicographic order on `ℕ × ℕ` using primitive `Nat.ble` and `Nat.beq`. -/
def lexLt (p q : ℕ × ℕ) : Bool :=
  match Nat.ble (Nat.succ p.1) q.1 with
  | true => true
  | false =>
    match Nat.beq p.1 q.1 with
    | true => Nat.ble (Nat.succ p.2) q.2
    | false => false

/-- Checks that `pts` is strictly increasing under `lexLt`. -/
def checkStrictlySorted : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest =>
    match lexLt p q with
    | true => checkStrictlySorted (q :: rest)
    | false => false

/-- Checks `(px, py)` and `(qx, qy)` against all third points `(rx, ry)` in a tail list using
the nonnegative `Nat` shoelace identity. -/
def checkWithQ (px py qx qy : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (rx, ry) :: rs =>
    match Nat.beq
      (Nat.add (Nat.add (Nat.mul qx ry) (Nat.mul px qy)) (Nat.mul py rx))
      (Nat.add (Nat.add (Nat.mul qy rx) (Nat.mul qx py)) (Nat.mul px ry)) with
    | true => false
    | false => checkWithQ px py qx qy rs

/-- Checks `(px, py)` against all ordered pairs `(q, r)` in a tail list. -/
def checkPairsWith (px py : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (qx, qy) :: qs =>
    match checkWithQ px py qx qy qs with
    | false => false
    | true => checkPairsWith px py qs

/-- Checks all ordered triples `(p, q, r)` in `pts` for non-collinearity. -/
def checkTriples : List (ℕ × ℕ) → Bool
  | [] => true
  | (px, py) :: ps =>
    match checkPairsWith px py ps with
    | false => false
    | true => checkTriples ps

/-- Primitive `Nat.beq` membership test for `(x, y)` in `List (ℕ × ℕ)`. -/
def memPair (x y : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (a, b) :: rest =>
    match Nat.beq x a, Nat.beq y b with
    | true, true => true
    | _, _ => memPair x y rest

/-- Checks closure of `pts` under horizontal reflection `(x, y) ↦ (n - 1 - x, y)`. -/
def checkHorizClosed (n : ℕ) (allPts : List (ℕ × ℕ)) : List (ℕ × ℕ) → Bool
  | [] => true
  | (x, y) :: rest =>
    match memPair (n - 1 - x) y allPts with
    | true => checkHorizClosed n allPts rest
    | false => false

/-- Checks closure of `pts` under vertical reflection `(x, y) ↦ (x, n - 1 - y)`. -/
def checkVertClosed (n : ℕ) (allPts : List (ℕ × ℕ)) : List (ℕ × ℕ) → Bool
  | [] => true
  | (x, y) :: rest =>
    match memPair x (n - 1 - y) allPts with
    | true => checkVertClosed n allPts rest
    | false => false

/-- Checks existence of `(x, y) ∈ pts` whose diagonal transpose `(y, x)` is not in `pts`. -/
def checkNotDiagClosed (allPts : List (ℕ × ℕ)) : List (ℕ × ℕ) → Bool
  | [] => false
  | (x, y) :: rest =>
    match memPair y x allPts with
    | false => true
    | true => checkNotDiagClosed allPts rest

/-- Master Boolean certificate checker for a `targetCard`-point configuration on `Fin n × Fin n`
belonging to Flammenkamp's strict `ort2` (`+`) symmetry class. -/
def checkStrictDoubleOrthoCert (n targetCard : ℕ) (pts : List (ℕ × ℕ)) : Bool :=
  Nat.beq pts.length targetCard &&
  checkInBounds n pts &&
  checkStrictlySorted pts &&
  checkTriples pts &&
  checkHorizClosed n pts pts &&
  checkVertClosed n pts pts &&
  checkNotDiagClosed pts pts

/-- Converts a list of coordinate pairs into a `Finset (Fin n × Fin n)`. -/
def toGridFinset (n : ℕ) : List (ℕ × ℕ) → Finset (Fin n × Fin n)
  | [] => ∅
  | p :: ps =>
    if h : p.1 < n ∧ p.2 < n then
      insert (⟨p.1, h.1⟩, ⟨p.2, h.2⟩) (toGridFinset n ps)
    else
      toGridFinset n ps

theorem nat_ble_false_iff (a b : ℕ) : Nat.ble a b = false ↔ b < a := by
  rw [← Bool.not_eq_true, Nat.ble_eq]
  omega

theorem nat_beq_false_iff (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

theorem lexLt_iff (p q : ℕ × ℕ) :
    lexLt p q = true ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  unfold lexLt
  cases h1 : Nat.ble (Nat.succ p.1) q.1
  · rw [nat_ble_false_iff] at h1
    cases h2 : Nat.beq p.1 q.1
    · rw [nat_beq_false_iff] at h2
      simp only [Bool.false_eq_true, false_iff]
      omega
    · rw [Nat.beq_eq] at h2
      simp only [Nat.ble_eq]
      omega
  · rw [Nat.ble_eq] at h1
    simp only [true_iff]
    omega

theorem lexLt_trans {a b c : ℕ × ℕ}
    (hab : lexLt a b = true) (hbc : lexLt b c = true) : lexLt a c = true := by
  rw [lexLt_iff] at hab hbc ⊢
  omega

theorem lexLt_irrefl (a : ℕ × ℕ) : lexLt a a = false := by
  cases h : lexLt a a
  · rfl
  · exfalso
    rw [lexLt_iff] at h
    omega

theorem lexLt_asymm {a b : ℕ × ℕ} (hab : lexLt a b = true) : lexLt b a = false := by
  cases hba : lexLt b a
  · rfl
  · exfalso
    have haa := lexLt_trans hab hba
    rw [lexLt_irrefl] at haa
    contradiction

theorem lexLt_trichotomy {a b : ℕ × ℕ} (hne : a ≠ b) :
    lexLt a b = true ∨ lexLt b a = true := by
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by_⟩
  rw [lexLt_iff, lexLt_iff]
  dsimp
  have hpair : ax ≠ bx ∨ ay ≠ by_ := by
    by_contra h
    apply hne
    ext <;> omega
  omega

theorem head_lexLt_tail_of_sorted : ∀ {p : ℕ × ℕ} {ps : List (ℕ × ℕ)},
    checkStrictlySorted (p :: ps) = true → ∀ q ∈ ps, lexLt p q = true
  | _, [], _, q, hq => nomatch hq
  | p, r :: rs, hsort, q, hq => by
    unfold checkStrictlySorted at hsort
    cases hpr : lexLt p r
    · rw [hpr] at hsort; contradiction
    · rw [hpr] at hsort
      rcases List.mem_cons.mp hq with rfl | hqrs
      · exact hpr
      · exact lexLt_trans hpr (head_lexLt_tail_of_sorted hsort q hqrs)

theorem tail_sorted_of_sorted {p : ℕ × ℕ} {ps : List (ℕ × ℕ)}
    (h : checkStrictlySorted (p :: ps) = true) : checkStrictlySorted ps = true := by
  cases ps with
  | nil => rfl
  | cons q qs =>
    unfold checkStrictlySorted at h
    cases hlt : lexLt p q <;> rw [hlt] at h
    · contradiction
    · exact h

theorem inBounds_of_checkInBounds : ∀ {n : ℕ} {pts : List (ℕ × ℕ)},
    checkInBounds n pts = true → ∀ p ∈ pts, p.1 < n ∧ p.2 < n
  | _, [], _, p, hp => nomatch hp
  | n, (x, y) :: ps, hb, p, hp => by
    unfold checkInBounds at hb
    cases hx : Nat.ble (Nat.succ x) n <;> rw [hx] at hb
    · contradiction
    · cases hy : Nat.ble (Nat.succ y) n <;> rw [hy] at hb
      · contradiction
      · simp only [Nat.ble_eq] at hx hy
        rcases List.mem_cons.mp hp with rfl | hps
        · exact ⟨by omega, by omega⟩
        · exact inBounds_of_checkInBounds hb p hps

theorem mem_toGridFinset_iff {n : ℕ} : ∀ {pts : List (ℕ × ℕ)}
    (_hb : checkInBounds n pts = true) (p : Fin n × Fin n),
    p ∈ toGridFinset n pts ↔ (p.1.1, p.2.1) ∈ pts
  | [], _, p => by simp [toGridFinset]
  | (x, y) :: ps, hb, p => by
    have hxy := inBounds_of_checkInBounds hb (x, y) List.mem_cons_self
    have hps_b : checkInBounds n ps = true := by
      unfold checkInBounds at hb
      cases hx : Nat.ble (Nat.succ x) n <;> rw [hx] at hb
      · contradiction
      · cases hy : Nat.ble (Nat.succ y) n <;> rw [hy] at hb
        · contradiction
        · exact hb
    unfold toGridFinset
    rw [dite_eq_left_of_eq_true (eq_true hxy), Finset.mem_insert, mem_toGridFinset_iff hps_b p,
      List.mem_cons]
    constructor
    · rintro (heq | hmem)
      · left
        rcases p with ⟨⟨px, _⟩, ⟨py, _⟩⟩
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq ⊢
        exact heq
      · right; exact hmem
    · rintro (heq | hmem)
      · left
        rcases p with ⟨⟨px, _⟩, ⟨py, _⟩⟩
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq ⊢
        exact heq
      · right; exact hmem

theorem card_toGridFinset_eq_length {n : ℕ} : ∀ {pts : List (ℕ × ℕ)},
    checkInBounds n pts = true → checkStrictlySorted pts = true →
    (toGridFinset n pts).card = pts.length
  | [], _, _ => rfl
  | (x, y) :: ps, hb, hs => by
    have hxy := inBounds_of_checkInBounds hb (x, y) List.mem_cons_self
    have hps_b : checkInBounds n ps = true := by
      unfold checkInBounds at hb
      cases hx : Nat.ble (Nat.succ x) n <;> rw [hx] at hb
      · contradiction
      · cases hy : Nat.ble (Nat.succ y) n <;> rw [hy] at hb
        · contradiction
        · exact hb
    have hps_s : checkStrictlySorted ps = true := tail_sorted_of_sorted hs
    unfold toGridFinset
    rw [dite_eq_left_of_eq_true (eq_true hxy)]
    have hnotmem : ((⟨x, hxy.1⟩, ⟨y, hxy.2⟩) : Fin n × Fin n) ∉ toGridFinset n ps := by
      rw [mem_toGridFinset_iff hps_b]
      intro hmem
      have hlt := head_lexLt_tail_of_sorted hs (x, y) hmem
      rw [lexLt_irrefl] at hlt
      contradiction
    rw [Finset.card_insert_of_notMem hnotmem, card_toGridFinset_eq_length hps_b hps_s]
    rfl

theorem memPair_iff (x y : ℕ) : ∀ (pts : List (ℕ × ℕ)),
    memPair x y pts = true ↔ (x, y) ∈ pts
  | [] => by simp [memPair]
  | (a, b) :: rest => by
    unfold memPair
    cases hxa : Nat.beq x a <;> cases hyb : Nat.beq y b
    · rw [nat_beq_false_iff] at hxa
      rw [memPair_iff x y rest, List.mem_cons]
      constructor
      · intro h; right; exact h
      · rintro (heq | h)
        · exfalso; exact hxa (Prod.mk.inj heq).1
        · exact h
    · rw [nat_beq_false_iff] at hxa
      rw [memPair_iff x y rest, List.mem_cons]
      constructor
      · intro h; right; exact h
      · rintro (heq | h)
        · exfalso; exact hxa (Prod.mk.inj heq).1
        · exact h
    · rw [nat_beq_false_iff] at hyb
      rw [memPair_iff x y rest, List.mem_cons]
      constructor
      · intro h; right; exact h
      · rintro (heq | h)
        · exfalso; exact hyb (Prod.mk.inj heq).2
        · exact h
    · rw [Nat.beq_eq] at hxa hyb
      subst hxa; subst hyb
      simp

theorem shoelace_ne_of_checkWithQ {px py qx qy : ℕ} :
    ∀ {rs : List (ℕ × ℕ)}, checkWithQ px py qx qy rs = true →
    ∀ r ∈ rs, qx * r.2 + px * qy + py * r.1 ≠ qy * r.1 + qx * py + px * r.2
  | [], _, r, hr => nomatch hr
  | (rx, ry) :: rest, h, r, hr => by
    unfold checkWithQ at h
    cases hbeq : Nat.beq
      (Nat.add (Nat.add (Nat.mul qx ry) (Nat.mul px qy)) (Nat.mul py rx))
      (Nat.add (Nat.add (Nat.mul qy rx) (Nat.mul qx py)) (Nat.mul px ry)) <;>
      rw [hbeq] at h
    · rw [nat_beq_false_iff] at hbeq
      rcases List.mem_cons.mp hr with rfl | hrest
      · simpa only [Nat.add_eq, Nat.mul_eq] using hbeq
      · exact shoelace_ne_of_checkWithQ h r hrest
    · contradiction

theorem shoelace_ne_of_checkPairsWith {px py : ℕ} :
    ∀ {qs : List (ℕ × ℕ)}, checkPairsWith px py qs = true →
    checkStrictlySorted qs = true →
    ∀ q ∈ qs, ∀ r ∈ qs, lexLt q r = true →
    q.1 * r.2 + px * q.2 + py * r.1 ≠ q.2 * r.1 + q.1 * py + px * r.2
  | [], _, _, q, hq, _, _, _ => nomatch hq
  | (qx, qy) :: rest, hpairs, hsort, q, hq, r, hr, hqr => by
    unfold checkPairsWith at hpairs
    cases hw : checkWithQ px py qx qy rest <;> rw [hw] at hpairs
    · contradiction
    · rcases List.mem_cons.mp hq with rfl | hqrest
      · rcases List.mem_cons.mp hr with rfl | hrrest
        · rw [lexLt_irrefl] at hqr; contradiction
        · exact shoelace_ne_of_checkWithQ hw r hrrest
      · rcases List.mem_cons.mp hr with rfl | hrrest
        · have hlt := head_lexLt_tail_of_sorted hsort q hqrest
          rw [lexLt_asymm hqr] at hlt; contradiction
        · exact shoelace_ne_of_checkPairsWith hpairs (tail_sorted_of_sorted hsort)
            q hqrest r hrrest hqr

theorem shoelace_ne_of_checkTriples :
    ∀ {pts : List (ℕ × ℕ)}, checkTriples pts = true →
    checkStrictlySorted pts = true →
    ∀ p ∈ pts, ∀ q ∈ pts, ∀ r ∈ pts, lexLt p q = true → lexLt q r = true →
    q.1 * r.2 + p.1 * q.2 + p.2 * r.1 ≠ q.2 * r.1 + q.1 * p.2 + p.1 * r.2
  | [], _, _, p, hp, _, _, _, _, _, _ => nomatch hp
  | (px, py) :: rest, htri, hsort, p, hp, q, hq, r, hr, hpq, hqr => by
    unfold checkTriples at htri
    cases hpw : checkPairsWith px py rest <;> rw [hpw] at htri
    · contradiction
    · have hpr : lexLt p r = true := lexLt_trans hpq hqr
      rcases List.mem_cons.mp hp with rfl | hprest
      · have hqrest : q ∈ rest := by
          rcases List.mem_cons.mp hq with rfl | hm
          · rw [lexLt_irrefl] at hpq; contradiction
          · exact hm
        have hrrest : r ∈ rest := by
          rcases List.mem_cons.mp hr with rfl | hm
          · rw [lexLt_irrefl] at hpr; contradiction
          · exact hm
        exact shoelace_ne_of_checkPairsWith hpw (tail_sorted_of_sorted hsort) q hqrest r hrrest hqr
      · have hqrest : q ∈ rest := by
          rcases List.mem_cons.mp hq with rfl | hm
          · have hlt := head_lexLt_tail_of_sorted hsort p hprest
            rw [lexLt_asymm hpq] at hlt; contradiction
          · exact hm
        have hrrest : r ∈ rest := by
          rcases List.mem_cons.mp hr with rfl | hm
          · have hlt := head_lexLt_tail_of_sorted hsort p hprest
            rw [lexLt_asymm hpr] at hlt; contradiction
          · exact hm
        exact shoelace_ne_of_checkTriples htri (tail_sorted_of_sorted hsort)
          p hprest q hqrest r hrrest hpq hqr

theorem areCollinear_swap_qr {n : ℕ} {p q r : Fin n × Fin n}
    (h : AreCollinear p q r) : AreCollinear p r q := by
  unfold AreCollinear at h ⊢
  have hid :
      ((r.1 : ℤ) - p.1) * (q.2 - p.2) - (r.2 - p.2) * (q.1 - p.1) =
        -(((q.1 : ℤ) - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)) := by ring
  linarith

theorem areCollinear_swap_pq {n : ℕ} {p q r : Fin n × Fin n}
    (h : AreCollinear p q r) : AreCollinear q p r := by
  unfold AreCollinear at h ⊢
  have hid :
      ((p.1 : ℤ) - q.1) * (r.2 - q.2) - (p.2 - q.2) * (r.1 - q.1) =
        -(((q.1 : ℤ) - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)) := by ring
  linarith

theorem not_areCollinear_of_shoelace_ne {n : ℕ} {p q r : Fin n × Fin n}
    (hne : q.1.1 * r.2.1 + p.1.1 * q.2.1 + p.2.1 * r.1.1 ≠
      q.2.1 * r.1.1 + q.1.1 * p.2.1 + p.1.1 * r.2.1) :
    ¬ AreCollinear p q r := by
  intro hcol
  unfold AreCollinear at hcol
  apply hne
  have hz :
      ((q.1.1 * r.2.1 + p.1.1 * q.2.1 + p.2.1 * r.1.1 : ℕ) : ℤ) =
        ((q.2.1 * r.1.1 + q.1.1 * p.2.1 + p.1.1 * r.2.1 : ℕ) : ℤ) := by
    push_cast
    have hid :
        (q.1.1 : ℤ) * r.2.1 + p.1.1 * q.2.1 + p.2.1 * r.1.1 -
          ((q.2.1 : ℤ) * r.1.1 + q.1.1 * p.2.1 + p.1.1 * r.2.1) =
        ((q.1.1 : ℤ) - p.1.1) * (r.2.1 - p.2.1) -
          ((q.2.1 : ℤ) - p.2.1) * (r.1.1 - p.1.1) := by ring
    linarith
  exact Nat.cast_injective hz

theorem isNoThreeInLine_of_checks {n : ℕ} {pts : List (ℕ × ℕ)}
    (hb : checkInBounds n pts = true)
    (hs : checkStrictlySorted pts = true)
    (ht : checkTriples pts = true) :
    IsNoThreeInLine (toGridFinset n pts) := by
  intro p hp q hq r hr hpq hpr hqr hcol
  have hp_m := (mem_toGridFinset_iff hb p).mp hp
  have hq_m := (mem_toGridFinset_iff hb q).mp hq
  have hr_m := (mem_toGridFinset_iff hb r).mp hr
  have hpair_ne : ∀ {u v : Fin n × Fin n}, u ≠ v → (u.1.1, u.2.1) ≠ (v.1.1, v.2.1) := by
    intro u v huv heq
    apply huv
    rcases u with ⟨⟨ux, _⟩, ⟨uy, _⟩⟩
    rcases v with ⟨⟨vx, _⟩, ⟨vy, _⟩⟩
    simp only [Prod.mk.injEq] at heq
    ext <;> [exact heq.1; exact heq.2]
  have hord : ∀ {a b c : Fin n × Fin n},
      (a.1.1, a.2.1) ∈ pts → (b.1.1, b.2.1) ∈ pts → (c.1.1, c.2.1) ∈ pts →
      lexLt (a.1.1, a.2.1) (b.1.1, b.2.1) = true →
      lexLt (b.1.1, b.2.1) (c.1.1, c.2.1) = true →
      ¬ AreCollinear a b c := fun ha hb_m hc hab hbc =>
    not_areCollinear_of_shoelace_ne (shoelace_ne_of_checkTriples ht hs _ ha _ hb_m _ hc hab hbc)
  rcases lexLt_trichotomy (hpair_ne hpq) with hpq_lt | hqp_lt
  · rcases lexLt_trichotomy (hpair_ne hqr) with hqr_lt | hrq_lt
    · exact hord hp_m hq_m hr_m hpq_lt hqr_lt hcol
    · rcases lexLt_trichotomy (hpair_ne hpr) with hpr_lt | hrp_lt
      · exact hord hp_m hr_m hq_m hpr_lt hrq_lt (areCollinear_swap_qr hcol)
      · exact hord hr_m hp_m hq_m hrp_lt hpq_lt
          (areCollinear_swap_pq (areCollinear_swap_qr hcol))
  · rcases lexLt_trichotomy (hpair_ne hpr) with hpr_lt | hrp_lt
    · exact hord hq_m hp_m hr_m hqp_lt hpr_lt (areCollinear_swap_pq hcol)
    · rcases lexLt_trichotomy (hpair_ne hqr) with hqr_lt | hrq_lt
      · exact hord hq_m hr_m hp_m hqr_lt hrp_lt
          (areCollinear_swap_qr (areCollinear_swap_pq hcol))
      · exact hord hr_m hq_m hp_m hrq_lt hqp_lt
          (areCollinear_swap_pq (areCollinear_swap_qr (areCollinear_swap_pq hcol)))

theorem horizClosed_of_check {n : ℕ} {allPts : List (ℕ × ℕ)} :
    ∀ {sub : List (ℕ × ℕ)}, checkHorizClosed n allPts sub = true →
    ∀ p ∈ sub, (n - 1 - p.1, p.2) ∈ allPts
  | [], _, p, hp => nomatch hp
  | (x, y) :: rest, h, p, hp => by
    unfold checkHorizClosed at h
    cases hm : memPair (n - 1 - x) y allPts <;> rw [hm] at h
    · contradiction
    · rcases List.mem_cons.mp hp with rfl | hrest
      · exact (memPair_iff (n - 1 - x) y allPts).mp hm
      · exact horizClosed_of_check h p hrest

theorem vertClosed_of_check {n : ℕ} {allPts : List (ℕ × ℕ)} :
    ∀ {sub : List (ℕ × ℕ)}, checkVertClosed n allPts sub = true →
    ∀ p ∈ sub, (p.1, n - 1 - p.2) ∈ allPts
  | [], _, p, hp => nomatch hp
  | (x, y) :: rest, h, p, hp => by
    unfold checkVertClosed at h
    cases hm : memPair x (n - 1 - y) allPts <;> rw [hm] at h
    · contradiction
    · rcases List.mem_cons.mp hp with rfl | hrest
      · exact (memPair_iff x (n - 1 - y) allPts).mp hm
      · exact vertClosed_of_check h p hrest

theorem exists_not_diag_of_check {allPts : List (ℕ × ℕ)} :
    ∀ {sub : List (ℕ × ℕ)}, checkNotDiagClosed allPts sub = true →
    ∃ p ∈ sub, (p.2, p.1) ∉ allPts
  | [], h => nomatch h
  | (x, y) :: rest, h => by
    unfold checkNotDiagClosed at h
    cases hm : memPair y x allPts <;> rw [hm] at h
    · refine ⟨(x, y), List.mem_cons_self, ?_⟩
      intro hmem
      have ht := (memPair_iff y x allPts).mpr hmem
      rw [hm] at ht
      contradiction
    · rcases exists_not_diag_of_check h with ⟨p, hpsub, hpnot⟩
      exact ⟨p, List.mem_cons_of_mem _ hpsub, hpnot⟩

/-- **Master Soundness Theorem**: if `checkStrictDoubleOrthoCert n targetCard pts = true`, then
`toGridFinset n pts` is a no-three-in-line subset of `Fin n × Fin n` of exact cardinality
`targetCard` belonging to Flammenkamp's strict `ort2` (`+`) symmetry class. -/
theorem strictDoubleOrtho_of_cert {n targetCard : ℕ} {pts : List (ℕ × ℕ)}
    (hcert : checkStrictDoubleOrthoCert n targetCard pts = true) :
    (toGridFinset n pts).card = targetCard ∧
    IsNoThreeInLine (toGridFinset n pts) ∧
    IsStrictlyDoubleOrthoInvariant (toGridFinset n pts) := by
  unfold checkStrictDoubleOrthoCert at hcert
  simp only [Bool.and_eq_true, Nat.beq_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨hlen, hb⟩, hs⟩, ht⟩, hhc⟩, hvc⟩, hnd⟩
  refine ⟨?_, isNoThreeInLine_of_checks hb hs ht, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rw [card_toGridFinset_eq_length hb hs, hlen]
  · intro p hp
    rw [mem_toGridFinset_iff hb] at hp ⊢
    exact horizClosed_of_check hhc (p.1.1, p.2.1) hp
  · intro p hp
    rw [mem_toGridFinset_iff hb] at hp ⊢
    exact vertClosed_of_check hvc (p.1.1, p.2.1) hp
  · intro hdiag
    rcases exists_not_diag_of_check hnd with ⟨⟨x, y⟩, hmem, hnot⟩
    have hxy := inBounds_of_checkInBounds hb (x, y) hmem
    let pt : Fin n × Fin n := (⟨x, hxy.1⟩, ⟨y, hxy.2⟩)
    have hpt : pt ∈ toGridFinset n pts := (mem_toGridFinset_iff hb pt).mpr hmem
    have hsw : diagSwap pt ∈ toGridFinset n pts := hdiag pt hpt
    exact hnot ((mem_toGridFinset_iff hb (diagSwap pt)).mp hsw)

end TruthMines.Results.NoThreeInLine
