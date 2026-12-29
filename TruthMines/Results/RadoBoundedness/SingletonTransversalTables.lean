module

public import TruthMines.Results.RadoBoundedness.SingletonTransversals

/-!
# Unit sections at two and five

The five-adic tables list twenty exceptional units for each coefficient. The
other two tags alternate along the cycle through each exceptional unit. A
finite test checks coverage and every required cancellation modulo the cube.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.SingletonTransversals

private abbrev Rows := List (List ℕ)

private def row (S : Rows) (i : ℕ) := S.getD i []

private def check (q b : ℕ) (S : Rows) : Bool :=
  ((List.range q).all fun n =>
    !(n.Coprime q) || (List.range 3).any fun i => (row S i).contains n) &&
  ((List.range 3).all fun i => (row S i).all fun x =>
    (row S i).all fun y => (x+b*y)%q != 0) &&
  ((row S 2).all fun x => (row S 2).all fun y =>
    (x+y)%q != 0 && (b*x+y)%q != 0 &&
    (row S 2).all fun z => (x+b*y+z)%q != 0)

private lemma tags_of_check {p b : ℕ} (hp : p.Prime) {S : Rows}
    (h : check (p^3) b S = true) : Nonempty (Tags p b) := by
  classical
  let _ : NeZero (p^3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have cover (x : (ZMod (p^3))ˣ) : ∃ i : Fin 3, (x : ZMod (p^3)).val ∈ row S i.val := by
    have H := h.1.1 _ (ZMod.val_lt (x : ZMod (p^3)))
    have hx : decide ((x : ZMod (p^3)).val.Coprime (p^3)) = true :=
      decide_eq_true (ZMod.val_coe_unit_coprime x)
    rw [hx] at H
    change ((List.range 3).any fun i => (row S i).contains (x : ZMod (p^3)).val) = true at H
    obtain ⟨i, hi, hmem⟩ := List.any_eq_true.mp H
    rw [List.contains_iff_mem] at hmem
    rw [List.mem_range] at hi
    exact ⟨⟨i,hi⟩,hmem⟩
  let tag (x : (ZMod (p^3))ˣ) := (cover x).choose
  have mem (x : (ZMod (p^3))ˣ) : (x : ZMod (p^3)).val ∈ row S (tag x).val :=
    (cover x).choose_spec
  have cast_ne (n : ℕ) (hn : n % (p^3) ≠ 0) : (n : ZMod (p^3)) ≠ 0 := by
    intro h0
    apply hn
    simpa using (ZMod.natCast_eq_natCast_iff' n 0 (p^3)).mp (by simpa using h0)
  refine ⟨⟨tag, ?_, ?_⟩⟩
  · intro x y hxy
    have my := mem y
    rw [← hxy] at my
    have H := h.1.2 _ (tag x).isLt _ (mem x) _ my
    simp only [bne_iff_ne] at H
    simpa using cast_ne _ H
  · intro x y z hx hy hz
    have mx := mem x
    have my := mem y
    have mz := mem z
    rw [hx] at mx
    rw [hy] at my
    rw [hz] at mz
    have h1 := h.2 _ mx _ mz
    have h2 := h.2 _ my _ mz
    have h3 := (h.2 _ mx _ my).2 _ mz
    simp only [bne_iff_ne] at h1 h2 h3
    exact ⟨by simpa using cast_ne _ h1.1.1, by simpa using cast_ne _ h2.1.2,
      by simpa using cast_ne _ h3⟩

private def exceptional : ℕ → List ℕ
  | 24 => [1, 12, 13, 17, 18, 19, 36, 41, 57, 58, 59, 64, 81, 97, 98, 99, 102, 103, 104, 121]
  | 49 => [1, 34, 39, 44, 52, 53, 56, 57, 58, 61, 63, 66, 99, 104, 112, 117, 118, 121, 122, 123]
  | 74 => [1, 2, 3, 16, 17, 18, 29, 31, 32, 44, 46, 59, 61, 74, 83, 89, 97, 98, 112, 113]
  | 99 => [1, 2, 9, 14, 18, 41, 42, 54, 58, 61, 63, 81, 82, 87, 94, 98, 99, 103, 121, 122]
  | _ => []

private def rows (p b : ℕ) : Rows :=
  if p = 2 then [[1, 3], [5, 7], []] else
    let q := p^3
    let X := exceptional b
    let orbit (parity : ℕ) := X.flatMap fun x =>
      ((List.range (p-1)).filter fun j => j%2 == parity).map fun j => (q-b)^(j+1) * x % q
    [orbit 0, orbit 1, X]

private def coeff5 : List ℕ := [24, 49, 74, 99]

private theorem checked5 : (coeff5.all fun b => check 125 b (rows 5 b)) = true := by
  decide +kernel

private lemma coeff5_mem : ∀ b : ZMod 125, ∀ k : ZMod 125, b+1 = 25*k → b+1 ≠ 0 →
    b.val ∈ coeff5 := by decide +kernel

theorem cube_sections_two : CubeSections 2 := by
  intro b hk hn
  obtain ⟨k,hk⟩ := hk
  have H : ∀ b k : ZMod 8, b+1=4*k → b+1 ≠ 0 → b=3 := by decide +kernel
  obtain rfl := H b k hk hn
  exact tags_of_check (p := 2) (b := 3) (S := rows 2 3) (by decide) (by decide +kernel)

theorem cube_sections_five : CubeSections 5 := by
  intro b hk hn
  obtain ⟨k,hk⟩ := hk
  have H := checked5
  simp only [List.all_eq_true] at H
  have J := tags_of_check (p := 5) (by decide) (H _ (coeff5_mem b k hk hn))
  simpa using J

/-- Eleven colours suffice at singleton cubes over two or five when the sum
of the other two coefficients has valuation two. -/
theorem minColours_le_11_of_singleton_cube_small_prime {p : ℕ} (hp : p=2 ∨ p=5)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a+b ≠ 0)
    (hva : vp p a = 0) (hvb : vp p b = 0) (hvc : vp p c = 3) (hsum : vp p (a+b) = 2) :
    minColours ![a,b,c] ≤ 11 := by
  apply minColours_le_of_avoids
  apply (avoidsColoring_iff_avoidsThree a b c 11).mpr
  rcases hp with rfl | rfl
  · exact avoids_of_cube_sections (by decide) cube_sections_two ha hb hc hab hva hvb hvc hsum
  · exact avoids_of_cube_sections (by decide) cube_sections_five ha hb hc hab hva hvb hvc hsum

end TruthMines.RadoBoundedness.SingletonTransversals
