module

public import TruthMines.Results.SphericalPoints.Signature

/-!
# Realizing the dihedral and exceptional signatures

The degree-two identity holds for all k. The exceptional cases use the
finite table in both orientations. Cycling preserves the orientation.
-/

@[expose] public section

namespace SphericalPoints

variable {p q r k : ℕ}

def Fits (p q r : ℕ) : Prop :=
  ∃ s : Signature, s.p .a = p ∧ s.p .b = q ∧ s.p .c = r

lemma Fits.rotate (h : Fits p q r) : Fits q r p := by
  obtain ⟨s,rfl,rfl,rfl⟩ := h
  let t : Signature :=
    { p := fun i => s.p i.next
      n := fun i => s.n i.next
      m := s.m
      hp := fun i => s.hp i.next
      hn := fun i => s.hn i.next
      product := fun i => s.product i.next
      sum := s.balance .b
      stop := fun i => by simpa using s.stop i.next }
  exact ⟨t,rfl,rfl,rfl⟩

lemma dihedral (hk : 2 ≤ k) : Fits 2 2 k := by
  let s : Signature :=
    { p := vec 2 2 k
      n := vec k k 2
      m := 2*k
      hp := fun i => by cases i <;> simp [vec,hk]
      hn := fun i => by cases i <;> simp [vec,hk]
      product := fun i => by cases i <;> simp [vec,mul_comm]
      sum := by simp [vec,two_mul]
      stop := fun i => by
        cases i
        · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
        · exact Or.inl (Table.stop_two k) }
  exact ⟨s,rfl,rfl,rfl⟩

lemma fits_of_stops {a b c m : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hx : a*p = m) (hy : b*q = m) (hz : c*r = m) (he : a+b+c = m+2)
    (h₁ : Table.Stops a b c) (h₂ : Table.Stops b c a) (h₃ : Table.Stops c a b) :
    Fits p q r := by
  let s : Signature :=
    { p := vec p q r
      n := vec a b c
      m := m
      hp := fun i => by cases i <;> assumption
      hn := fun i => by cases i <;> assumption
      product := fun i => by cases i <;> assumption
      sum := he
      stop := fun i => by
        cases i
        · exact Or.inl h₁
        · exact Or.inl h₂
        · exact Or.inl h₃ }
  exact ⟨s,rfl,rfl,rfl⟩

open Table in
theorem exceptional (hk : 3 ≤ k) (hk' : k ≤ 5) : Fits 2 3 k ∧ Fits 2 k 3 := by
  interval_cases k
  · have h : Fits 2 3 3 := by
      apply fits_of_stops (m := 12) _ _ _ _ _ _ _ _ _ _ stop_6_4_4 stop_4_4_6 stop_4_6_4 <;> decide
    exact ⟨h,h⟩
  · constructor
    · apply fits_of_stops (m := 24) _ _ _ _ _ _ _ _ _ _ stop_12_8_6 stop_8_6_12 stop_6_12_8 <;> decide
    · apply fits_of_stops (m := 24) _ _ _ _ _ _ _ _ _ _ stop_12_6_8 stop_6_8_12 stop_8_12_6 <;> decide
  · constructor
    · apply fits_of_stops (m := 60) _ _ _ _ _ _ _ _ _ _ stop_30_20_12 stop_20_12_30 stop_12_30_20 <;> decide
    · apply fits_of_stops (m := 60) _ _ _ _ _ _ _ _ _ _ stop_30_12_20 stop_12_20_30 stop_20_30_12 <;> decide

end SphericalPoints
