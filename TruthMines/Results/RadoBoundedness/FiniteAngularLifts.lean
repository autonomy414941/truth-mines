module

public import TruthMines.Results.RadoBoundedness.AngularBlockSections

/-!
# Finite angular lifts at five and seven

The rows list admissible high digits for every nonzero residue modulo the
prime square. Each orbit hits the corresponding row, and the row choices
avoid both binary and ternary cancellation.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.SingletonTransversals

private def table {q : ℕ} (rows : List (List ℕ)) (r : ZMod q) : List (ZMod q) :=
  (rows.getD r.val []).map Nat.cast

private def checked (q : ℕ) (rows : List (List ℕ)) : Prop :=
  let T := table (q := q) rows
  (∀ r a : Fin q, (r.val : ZMod q) ≠ 0 →
    ∃ j : Fin q, (a.val : ZMod q) - r.val*j.val ∈ T r.val) ∧
  (∀ r : Fin q, (r.val : ZMod q) ≠ 0 → ∀ u ∈ T r.val, ∀ v ∈ T r.val,
    (r.val : ZMod q)+u-v ≠ 0) ∧
  (∀ r : Fin q, (r.val : ZMod q) ≠ 0 → ∀ u ∈ T r.val, ∀ v ∈ T (-(r.val : ZMod q)),
    1+u+v ≠ 0) ∧
  (∀ r s : Fin q, ∀ u ∈ T r.val, ∀ v ∈ T s.val, ∀ w ∈ T ((r.val : ZMod q)+s.val),
    let A := (r.val : ZMod q)+s.val+u+v-w
    A ≠ 0 ∧ A+1 ≠ 0)

private noncomputable def ofChecked {q : ℕ} [NeZero q] {rows : List (List ℕ)}
    (h : checked q rows) : AngularLifts (q : ℤ) := by
  classical
  obtain ⟨hits,adj,bin,tri⟩ := h
  let idx (r : ZMod q) : Fin q := ⟨r.val, r.val_lt⟩
  have idx_eq (r : ZMod q) : ((idx r).val : ZMod q) = r := ZMod.natCast_zmod_val _
  have hit (r a : ZMod q) (hr : r ≠ 0) : ∃ j : ZMod q, a-r*j ∈ table rows r := by
    obtain ⟨j,hj⟩ := hits (idx r) (idx a) (by simpa only [idx_eq] using hr)
    exact ⟨j.val,by simpa only [idx_eq] using hj⟩
  let jump (r a : ZMod q) := if hr : r=0 then 0 else (hit r a hr).choose
  let pick (r a : ZMod q) := a-r*jump r a
  have mem (r a : ZMod q) (hr : r≠0) : pick r a ∈ table rows r := by
    simpa [pick,jump,hr] using (hit r a hr).choose_spec
  let F (r a : ℤ) := ((pick (r : ZMod q) (a : ZMod q)).val : ℤ)
  have castF (r a : ℤ) : (F r a : ZMod q) = pick (r : ZMod q) (a : ZMod q) := by simp [F]
  have zero (x : ℤ) : ((x : ZMod q)=0) ↔ (q : ℤ) ∣ x := ZMod.intCast_zmod_eq_zero_iff_dvd x q
  refine ⟨F,?_,?_,?_,?_⟩
  · intro r a
    refine ⟨(jump (r : ZMod q) (a : ZMod q)).val,(zero _).mp ?_⟩
    push_cast
    rw [castF, ZMod.natCast_zmod_val]
    dsimp only [pick]
    ring
  · intro r a b hr H
    have e := adj (idx r) (by simpa only [idx_eq] using (zero r).not.mpr hr)
    simp only [idx_eq] at e
    have E := e _ (mem _ a ((zero r).not.mpr hr)) _ (mem _ b ((zero r).not.mpr hr))
    apply E
    simpa only [Int.cast_sub,Int.cast_add,castF] using (zero _).mpr H
  · intro x z a b hx hsum H
    have hz : (z : ZMod q) = -(x : ZMod q) := by
      have e := (zero _).mpr hsum
      push_cast at e
      linear_combination e
    have e := bin (idx x) (by simpa only [idx_eq] using (zero x).not.mpr hx)
    simp only [idx_eq,←hz] at e
    apply e _ (mem _ a ((zero x).not.mpr hx)) _ (mem _ b (by rw [hz]; simpa using (zero x).not.mpr hx))
    simpa only [Int.cast_add,Int.cast_one,castF] using (zero _).mpr H
  · intro x y z a b c δ hx hy hz hs hδ hδ' H
    have he : (x : ZMod q)+(z : ZMod q)=(y : ZMod q) := by
      have e := (zero _).mpr hs
      push_cast at e
      linear_combination e
    have e := tri (idx x) (idx z)
    simp only [idx_eq,he] at e
    obtain ⟨h₀,h₁⟩ := e _ (mem _ a ((zero x).not.mpr hx)) _ (mem _ c ((zero z).not.mpr hz))
      _ (mem _ b ((zero y).not.mpr hy))
    rcases (show δ=0 ∨ δ=1 from by omega) with rfl | rfl
    · apply h₀
      simpa only [Int.cast_add,Int.cast_sub,Int.cast_zero,add_zero,castF] using (zero _).mpr H
    · apply h₁
      simpa only [Int.cast_add,Int.cast_sub,Int.cast_one,castF] using (zero _).mpr H

private def rows25 : List (List ℕ) :=
  [[],[0],[0],[0],[0],[0,1,2,23,24],[22],[0],[4],[0],[1,2,3,4,5],[18],[2],[3],
   [0],[0,1,2,3,24],[3],[2],[10],[8],[7,8,9,10,11],[9],[10],[0],[17]]

private def rows49 : List (List ℕ) :=
  [[],[0],[46],[47],[26],[39],[40],[17,18,19,20,21,22,23],[41],[20],[20],[30],
   [28],[46],[26,27,28,29,30,31,32],[32],[24],[24],[41],[26],[5],[37,38,39,40,41,42,43],
   [3],[2],[1],[0],[48],[48],[0,1,2,3,4,47,48],[48],[48],[48],[48],[48],[48],
   [42,43,44,45,46,47,48],[48],[48],[48],[48],[48],[47],[42,43,44,45,46,47,48],
   [48],[48],[47],[46],[46],[47]]

private def checkRow (q : ℕ) (rows : Array (List ℕ)) (r : ℕ) : Bool :=
  let Tr := rows.getD r []
  let Tneg := rows.getD ((q - r % q) % q) []
  let rg := List.range q
  (r % q == 0 || rg.all fun a => rg.any fun j => Tr.any fun u => (a + q * q - (r * j) % q) % q == u % q) &&
  (r % q == 0 || Tr.all fun u => Tr.all fun v => (r + u + q - v % q) % q != 0) &&
  (r % q == 0 || Tr.all fun u => Tneg.all fun v => (1 + u + v) % q != 0) &&
  rg.all fun j =>
    let Tj := rows.getD j []
    let Ts := rows.getD ((r + j) % q) []
    Tr.all fun u => Tj.all fun v => Ts.all fun w =>
      let A := (r + j + u + v + q - w % q) % q
      A != 0 && (A + 1) % q != 0

private lemma zmod_eq_zero_of_mod_ne_zero {q a b : ℕ} [NeZero q]
    (h : (a + q - b % q) % q ≠ 0) : (a : ZMod q) - (b : ZMod q) ≠ 0 := by
  intro he
  apply h
  have h1 : ((a + q - b % q : ℕ) : ZMod q) = 0 := by
    have hlt : b % q ≤ a + q := le_trans (Nat.mod_lt b (NeZero.pos q)).le (Nat.le_add_left q a)
    rw [Nat.cast_sub hlt, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod]
    exact he
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ q).mp h1)

private lemma checked_of_rows {q : ℕ} [NeZero q] {rows : List (List ℕ)}
    (h : (List.range q).all (checkRow q rows.toArray) = true) : checked q rows := by
  have hget (i : ℕ) : rows.toArray.getD i [] = rows.getD i [] := by
    by_cases hi : i < rows.length <;> simp [Array.getD, List.getD, hi]
  simp only [List.all_eq_true, List.mem_range] at h
  have row (i : Fin q) := h i.val i.isLt
  simp only [checkRow, hget, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.all_eq_true, List.any_eq_true, List.mem_range, bne_iff_ne] at row
  refine ⟨?_,?_,?_,?_⟩
  · intro r a hr
    have hr0 : r.val % q ≠ 0 := by
      rw [Nat.mod_eq_of_lt r.isLt]
      intro hz; apply hr; simp [hz]
    obtain ⟨j, hj, u, hu, he⟩ := ((row r).1.1.1.resolve_left hr0) a.val a.isLt
    refine ⟨⟨j, hj⟩, ?_⟩
    unfold table
    rw [ZMod.val_natCast_of_lt r.isLt]
    apply List.mem_map.mpr
    refine ⟨u, hu, ?_⟩
    have hqpos : 0 < q := NeZero.pos q
    have hle : (r.val * j) % q ≤ a.val + q * q :=
      le_trans (Nat.mod_lt _ hqpos).le (le_trans (Nat.le_mul_self q) (Nat.le_add_left _ _))
    have hmod : (((a.val + q * q - (r.val * j) % q : ℕ) : ZMod q)) = (u : ZMod q) :=
      ZMod.val_injective q (by simpa only [ZMod.val_natCast] using he)
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
      ZMod.natCast_mod, Nat.cast_mul] at hmod
    exact hmod.symm
  · intro r hr u hu v hv
    have hr0 : r.val % q ≠ 0 := by
      rw [Nat.mod_eq_of_lt r.isLt]
      intro hz; apply hr; simp [hz]
    simp only [table, ZMod.val_natCast_of_lt r.isLt, List.mem_map] at hu hv
    obtain ⟨u, hu, rfl⟩ := hu
    obtain ⟨v, hv, rfl⟩ := hv
    have hne := ((row r).1.1.2.resolve_left hr0) u hu v hv
    have := zmod_eq_zero_of_mod_ne_zero (q := q) (a := r.val + u) (b := v) (by simpa [Nat.add_assoc] using hne)
    simpa [Nat.cast_add] using this
  · intro r hr u hu v hv
    have hr0 : r.val % q ≠ 0 := by
      rw [Nat.mod_eq_of_lt r.isLt]
      intro hz; apply hr; simp [hz]
    simp only [table, ZMod.val_natCast_of_lt r.isLt, List.mem_map] at hu
    have hneg : (-(r.val : ZMod q)).val = (q - r.val % q) % q := by
      rw [ZMod.neg_val', ZMod.val_natCast]
    simp only [table, hneg, List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hu
    obtain ⟨v, hv, rfl⟩ := hv
    have hne := ((row r).1.2.resolve_left hr0) u hu v hv
    intro he
    apply hne
    have : ((1 + u + v : ℕ) : ZMod q) = 0 := by simpa [Nat.cast_add] using he
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ q).mp this)
  · intro r s u hu v hv w hw
    simp only [table, ZMod.val_natCast_of_lt r.isLt, ZMod.val_natCast_of_lt s.isLt, List.mem_map] at hu hv
    have hsum : ((r.val : ZMod q) + s.val).val = (r.val + s.val) % q := by
      rw [← Nat.cast_add, ZMod.val_natCast]
    simp only [table, hsum, List.mem_map] at hw
    obtain ⟨u, hu, rfl⟩ := hu
    obtain ⟨v, hv, rfl⟩ := hv
    obtain ⟨w, hw, rfl⟩ := hw
    obtain ⟨h0, h1⟩ := (row r).2 s.val s.isLt u hu v hv w hw
    constructor
    · have := zmod_eq_zero_of_mod_ne_zero (q := q) (a := r.val + s.val + u + v) (b := w)
        (by simpa [Nat.add_assoc] using h0)
      simpa [Nat.cast_add] using this
    · have := zmod_eq_zero_of_mod_ne_zero (q := q) (a := r.val + s.val + u + v + 1) (b := w)
        (by
          have heq : (r.val + s.val + u + v + 1 + q - w % q) % q =
              ((r.val + s.val + u + v + q - w % q) % q + 1) % q := by
            have hlt : w % q ≤ r.val + s.val + u + v + q :=
              le_trans (Nat.mod_lt w (NeZero.pos q)).le (Nat.le_add_left _ _)
            rw [Nat.mod_add_mod]
            congr 1; omega
          rw [heq]; exact h1)
      simpa [Nat.cast_add, add_assoc, add_comm, add_left_comm, sub_eq_add_neg] using this

private theorem check25 : checked 25 rows25 := checked_of_rows (by decide +kernel)
private theorem check49 : checked 49 rows49 := checked_of_rows (by decide +kernel)

/-- Square-modulus angular lifts at the two small primes five and seven. -/
theorem square_angular_lifts {p : ℕ} (hp : p=5 ∨ p=7) : Nonempty (AngularLifts ((p : ℤ)^2)) := by
  rcases hp with rfl | rfl
  · exact ⟨ofChecked check25⟩
  · exact ⟨ofChecked check49⟩

/-- The sixth-power singleton case at five and seven. -/
theorem avoids_of_sixth_power_singleton {p : ℕ} (hp : p=5 ∨ p=7) {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a+b ≠ 0)
    (hva : vp p a = 0) (hvb : vp p b = 0) (hvc : vp p c = 6)
    (hs : vp p (a+b) ≤ 4) : AvoidsThree a b c 11 := by
  have prime : p.Prime := by rcases hp with rfl | rfl <;> decide
  by_cases he : vp p (a+b) ≤ 3
  · exact avoidsThree_of_one_pos_vp prime (by decide) ha hb hc hab hva hvb (by omega) (by omega)
  have heq : vp p (a+b) = 4 := by omega
  obtain ⟨L⟩ := square_angular_lifts hp
  exact avoids_of_prime_power_sections prime (C := 6) (e := 4) (d := 2) (by decide) (by decide)
    (by decide) (fun b' K h => ⟨L.section prime (by decide) b' K h⟩) ha hb hc hab hva hvb hvc heq

end TruthMines.RadoBoundedness.SingletonTransversals
