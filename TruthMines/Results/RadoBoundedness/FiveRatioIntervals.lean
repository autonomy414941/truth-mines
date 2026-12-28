module

public import TruthMines.Results.RadoBoundedness.CubicRatioColouring

/-!
# Ten colours for a coefficient ratio of five

The nonzero first digits, divided by the prime, belong to open intervals in
`(0,1)`. Their endpoints have denominator 210. Equal colours put every
nonempty weighted sum with weights `1,1,5` strictly between successive
integers. Index zero records an absent digit in the first-digit lifting lemma.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness
namespace FiveRatio

private def ends : Fin 17 → ℕ := ![0, 30, 35, 42, 60, 70, 84, 90, 105,
  120, 126, 140, 150, 168, 175, 180, 210]
private def lo (i : Fin 17) : ℕ := ends ⟨i.val-1, by omega⟩
private def hi (i : Fin 17) : ℕ := ends i
private def tag : Fin 17 → Fin 10 := ![0, 0, 8, 1, 1, 9, 2, 2, 3, 4, 5, 5, 8, 6, 6, 9, 7]

private def cell (n : Fin 210) : Fin 17 :=
  if n < 30 then 1 else if n < 35 then 2 else if n < 42 then 3 else
  if n < 60 then 4 else if n < 70 then 5 else if n < 84 then 6 else
  if n < 90 then 7 else if n < 105 then 8 else if n < 120 then 9 else
  if n < 126 then 10 else if n < 140 then 11 else if n < 150 then 12 else
  if n < 168 then 13 else if n < 175 then 14 else if n < 180 then 15 else 16

private theorem cell_bounds : ∀ n : Fin 210, lo (cell n) ≤ n.val ∧ n.val < hi (cell n) := by
  decide +kernel

private def compatible (i j : Fin 17) : Prop := i = 0 ∨ j = 0 ∨ tag i = tag j

private def classMembers (c : ℕ) : List (Fin 17) :=
  0 :: (List.finRange 17).filter (fun i => i.val != 0 && (tag i).val == c)

private def checkClass (c : ℕ) : Bool :=
  let ms := classMembers c
  ms.all fun i => ms.all fun j => ms.all fun k =>
    hi i + hi j + 5 * hi k ≤ 210 * ((lo i + lo j + 5 * lo k) / 210 + 1)

private theorem checkClasses_eq_true : (List.range 10).all checkClass = true := by
  decide

private theorem intervals : ∀ i j k : Fin 17,
    compatible i j → compatible j k → compatible i k →
    hi i + hi j + 5 * hi k ≤ 210 * ((lo i + lo j + 5 * lo k) / 210 + 1) := by
  have mem_class (c : Fin 10) (u : Fin 17) (hu : u = 0 ∨ tag u = c) : u ∈ classMembers c.val := by
    rcases hu with rfl | h
    · simp [classMembers]
    · by_cases hu0 : u = 0
      · subst hu0; simp [classMembers]
      · simp [classMembers, h, hu0]
  intro i j k hij hjk hik
  have hcol : ∃ c : Fin 10, (i = 0 ∨ tag i = c) ∧ (j = 0 ∨ tag j = c) ∧ (k = 0 ∨ tag k = c) := by
    by_cases hi0 : i = 0
    · by_cases hj0 : j = 0
      · exact ⟨tag k, Or.inl hi0, Or.inl hj0, Or.inr rfl⟩
      · exact ⟨tag j, Or.inl hi0, Or.inr rfl, hjk.elim (fun h => (hj0 h).elim) (fun h => h.elim Or.inl (fun e => Or.inr e.symm))⟩
    · refine ⟨tag i, Or.inr rfl, ?_, ?_⟩
      · exact hij.elim (fun h => (hi0 h).elim) (fun h => h.elim Or.inl (fun e => Or.inr e.symm))
      · exact hik.elim (fun h => (hi0 h).elim) (fun h => h.elim Or.inl (fun e => Or.inr e.symm))
  obtain ⟨c, hci, hcj, hck⟩ := hcol
  have hc := List.all_eq_true.mp checkClasses_eq_true c.val (List.mem_range.mpr c.isLt)
  simp only [checkClass, List.all_eq_true, decide_eq_true_eq] at hc
  exact hc i (mem_class c i hci) j (mem_class c j hcj) k (mem_class c k hck)

private def grid {p : ℕ} [NeZero p] (x : ZMod p) : Fin 210 :=
  ⟨210 * x.val / p, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne p))).mpr
    (Nat.mul_lt_mul_of_pos_left x.val_lt (by decide))⟩

private def index {p : ℕ} [NeZero p] (x : ZMod p) : Fin 17 :=
  if x = 0 then 0 else cell (grid x)

private theorem bounds {p : ℕ} (hp : p.Prime) (hlarge : 7 < p) [NeZero p] (x : ZMod p) :
    p * lo (index x) ≤ 210 * x.val ∧ 210 * x.val ≤ p * hi (index x) ∧
    (x ≠ 0 → p * lo (index x) < 210 * x.val ∧ 210 * x.val < p * hi (index x)) := by
  by_cases hx : x = 0
  · subst x
    simp [index,lo,hi,ends]
  have hcop : ¬ p ∣ 210 := by
    change ¬ p ∣ 2*3*5*7
    simp only [hp.dvd_mul]
    intro h
    rcases h with ((h|h)|h)|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
  have hunit : ¬ p ∣ x.val := fun h => hx (by
    rw [← ZMod.natCast_zmod_val x]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr h)
  have hrem : ¬ p ∣ 210*x.val := fun h => (hp.dvd_mul.mp h).elim hcop hunit
  have cb := cell_bounds (grid x)
  change lo (cell (grid x)) ≤ 210*x.val / p ∧ 210*x.val / p < hi (cell (grid x)) at cb
  have upper := (Nat.div_lt_iff_lt_mul hp.pos).mp cb.2
  have lower := (Nat.le_div_iff_mul_le hp.pos).mp cb.1
  have strict : lo (cell (grid x))*p < 210*x.val := lt_of_le_of_ne lower (fun he =>
    hrem ⟨_,he.symm.trans (Nat.mul_comm _ _)⟩)
  simp only [index,ite_eq_right hx]
  rw [Nat.mul_comm p, Nat.mul_comm p]
  exact ⟨strict.le,upper.le,fun _ => ⟨strict,upper⟩⟩

private theorem angular {p : ℕ} (hp : p.Prime) (hlarge : 7 < p) [NeZero p]
    (col : Fin 10) (x y z : ZMod p)
    (hx : x = 0 ∨ tag (index x) = col) (hy : y = 0 ∨ tag (index y) = col)
    (hz : z = 0 ∨ tag (index z) = col) (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : x+y+5*z ≠ 0 := by
  have comp (u v : ZMod p) (hu : u = 0 ∨ tag (index u) = col)
      (hv : v = 0 ∨ tag (index v) = col) : compatible (index u) (index v) := by
    rcases hu with rfl|hu
    · exact Or.inl (by simp [index])
    rcases hv with rfl|hv
    · exact Or.inr (Or.inl (by simp [index]))
    exact Or.inr (Or.inr (hu.trans hv.symm))
  have cert := intervals _ _ _ (comp x y hx hy) (comp y z hy hz) (comp x z hx hz)
  have bx := bounds hp hlarge x
  have by' := bounds hp hlarge y
  have bz := bounds hp hlarge z
  intro he
  have hd : p ∣ x.val+y.val+5*z.val := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using he)
  obtain ⟨m,hm⟩ := hd
  let l := lo (index x) + lo (index y) + 5*lo (index z)
  let h := hi (index x) + hi (index y) + 5*hi (index z)
  have mid : p*l < p*(210*m) ∧ p*(210*m) < p*h := by
    have heq : 210*x.val+210*y.val+5*(210*z.val) = 210*(p*m) := by omega
    dsimp [l,h]
    simp only [Nat.mul_add, Nat.mul_left_comm p 5, Nat.mul_left_comm p 210]
    rcases hn with hn|hn|hn
    · obtain ⟨_,_⟩ := bx.2.2 hn
      omega
    · obtain ⟨_,_⟩ := by'.2.2 hn
      omega
    · obtain ⟨_,_⟩ := bz.2.2 hn
      omega
  have left := Nat.lt_of_mul_lt_mul_left mid.1
  have right := Nat.lt_of_mul_lt_mul_left mid.2
  change h ≤ 210*(l/210+1) at cert
  omega

end FiveRatio

/-- Ten colours suffice when the coefficient residues at a prime above seven
are a nonzero multiple of `(1,1,5)`. -/
theorem avoidsThree_10_of_five_ratio {p : ℕ} (hp : p.Prime) (hlarge : 7 < p)
    {a b c : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ a-b)
    (hc : (p : ℤ) ∣ c-5*a) : AvoidsThree a b c 10 := by
  let : Fact p.Prime := ⟨hp⟩
  have nz : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hab : (a : ZMod p) - b = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb
  have hac : (c : ZMod p) - 5*a = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc
  apply avoidsThree_of_first_digit hp (fun x => FiveRatio.tag (FiveRatio.index x))
  intro k x y z hx hy hz hn heq
  apply FiveRatio.angular hp hlarge k x y z hx hy hz hn
  apply (mul_eq_zero.mp (show (a : ZMod p)*(x+y+5*z) = 0 by
    linear_combination heq + y*hab - z*hac)).resolve_left nz

theorem minColours_le_10_of_five_ratio {p : ℕ} (hp : p.Prime) (hlarge : 7 < p)
    (a : Fin 3 → ℤ) (ha : ¬ (p : ℤ) ∣ a 0) (hb : (p : ℤ) ∣ a 0-a 1)
    (hc : (p : ℤ) ∣ a 2-5*a 0) : minColours a ≤ 10 :=
  minColours_le_of_avoids (avoidsColoring_of_avoidsThree
    (avoidsThree_10_of_five_ratio hp hlarge ha hb hc))

end TruthMines.RadoBoundedness
