import TruthMines.RadoBoundedness.AngularBlockSections

/-!
# Finite angular lifts at five and seven

The rows list admissible high digits for every nonzero residue modulo the
prime square. Each orbit hits the corresponding row, and the row choices
avoid both binary and ternary cancellation.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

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

private def checkRow (q : ℕ) (rows : List (List ℕ)) (i : ℕ) : Bool :=
  let T := table (q := q) rows
  let r : ZMod q := i
  (r == 0 || (List.range q).all fun a => (List.range q).any fun j => (T r).contains (a-r*j)) &&
  (r == 0 || (T r).all fun u => (T r).all fun v => r+u-v != 0) &&
  (r == 0 || (T r).all fun u => (T (-r)).all fun v => 1+u+v != 0) &&
  (List.range q).all fun j => (T r).all fun u => (T j).all fun v => (T (r+j)).all fun w =>
    let A := r+j+u+v-w
    A != 0 && A+1 != 0

private lemma checked_of_rows {q : ℕ} {rows : List (List ℕ)}
    (h : (List.range q).all (checkRow q rows) = true) : checked q rows := by
  simp only [List.all_eq_true, List.mem_range] at h
  have row (i : Fin q) := h i.val i.isLt
  simp only [checkRow,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    List.all_eq_true,List.any_eq_true,List.mem_range,List.contains_iff_mem,bne_iff_ne] at row
  refine ⟨?_,?_,?_,?_⟩
  · intro r a hr
    obtain ⟨j,hj,h⟩ := ((row r).1.1.1.resolve_left hr) a.val a.isLt
    exact ⟨⟨j,hj⟩,h⟩
  · intro r hr
    exact (row r).1.1.2.resolve_left hr
  · intro r hr
    exact (row r).1.2.resolve_left hr
  · intro r s
    exact (row r).2 s.val s.isLt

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
