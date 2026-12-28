module

public import TruthMines.Results.FewDistances.ThreeDistance64.HexLiftPhase
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A half-turn meets only four consecutive small-epsilon sectors -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

/-- After shifting the right-tail boundary to zero, the side pattern
is tail, central, central, repeating after a half-turn. -/
noncomputable def smallSectorIndex (x : ℝ) : ℕ :=
  let k := ⌊(x+6/35)/3⌋₊
  let t := x+6/35-3*k
  3*k+if t<12/35 then 0 else if t<3/2+6/35 then 1 else 2

theorem smallSectorIndex_add_three {x : ℝ} (hx : 0≤x) :
    smallSectorIndex (x+3)=smallSectorIndex x+3 := by
  unfold smallSectorIndex
  have H : (x+3+6/35)/3=(x+6/35)/3+1 := by ring
  have hf : ⌊(x+3+6/35)/3⌋₊=⌊(x+6/35)/3⌋₊+1 := by
    rw [H]
    simpa only [Nat.cast_one] using Nat.floor_add_natCast (a := (x+6/35)/3) (by positivity) 1
  rw [hf]
  simp only [Nat.cast_add,Nat.cast_one]
  have ht : x+3+6/35-3*((⌊(x+6/35)/3⌋₊:ℝ)+1)=x+6/35-3*(⌊(x+6/35)/3⌋₊:ℝ) := by ring
  rw [ht]
  omega

theorem smallSectorIndex_mono : Monotone smallSectorIndex := by
  intro x y hxy
  let i := ⌊(x+6/35)/3⌋₊
  let j := ⌊(y+6/35)/3⌋₊
  have hij : i≤j := Nat.floor_mono (by linarith only [hxy])
  let s := x+6/35-3*i
  let t := y+6/35-3*j
  change 3*i+(if s<12/35 then 0 else if s<3/2+6/35 then 1 else 2)≤
    3*j+(if t<12/35 then 0 else if t<3/2+6/35 then 1 else 2)
  rcases eq_or_lt_of_le hij with h|h
  · have hs : s≤t := by
      change x+6/35-3*(i:ℝ)≤y+6/35-3*(j:ℝ)
      rw [h]
      linarith only [hxy]
    rw [h]
    split_ifs <;> first | omega | linarith
  · split_ifs <;> omega

/-- All sector numbers in an ordinary lifted half-turn are in one
four-sector window. -/
theorem smallSectorIndex_within_half_turn {a x : ℝ} (ha : 0≤a) (h₁ : a≤x) (h₂ : x≤a+3) :
    smallSectorIndex a≤smallSectorIndex x ∧ smallSectorIndex x≤smallSectorIndex a+3 := by
  have hm := smallSectorIndex_mono h₂
  rw [smallSectorIndex_add_three ha] at hm
  exact ⟨smallSectorIndex_mono h₁,hm⟩

def smallSectorBaseCap (i : ℕ) : ℕ := if i%3=0 then 3 else 9

private theorem four_consecutive_sector_budget (i : ℕ) :
    smallSectorBaseCap i+smallSectorBaseCap (i+1)+smallSectorBaseCap (i+2)+smallSectorBaseCap (i+3)≤30 := by
  have hi : i%3=0 ∨ i%3=1 ∨ i%3=2 := by omega
  have hm1 : (i+1)%3=(i%3+1)%3 := by omega
  have hm2 : (i+2)%3=(i%3+2)%3 := by omega
  have hm3 : (i+3)%3=i%3 := by omega
  rcases hi with h|h|h <;> simp [smallSectorBaseCap,hm1,hm2,hm3,h]

/-- A half-turn of local edges has at most thirty members once the
tail and central sector caps have been established. -/
theorem half_turn_card_le30_of_sector_caps {ι : Type*} (I : Finset ι) (s : ι → ℕ) (k : ℕ)
    (hw : ∀ i∈I,k≤s i ∧ s i≤k+3)
    (hcap : ∀ j∈Finset.Icc k (k+3),(I.filter (fun i => s i=j)).card≤smallSectorBaseCap j) :
    I.card≤30 := by
  have hS : I.card=∑ j∈Finset.Icc k (k+3),(I.filter (fun i => s i=j)).card :=
    Finset.card_eq_sum_card_fiberwise (fun i hi => Finset.mem_Icc.mpr (hw i hi))
  have hI : Finset.Icc k (k+3)={k,k+1,k+2,k+3} := by
    ext x
    simp only [Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    omega
  have hi : (∑ j∈Finset.Icc k (k+3),smallSectorBaseCap j)≤30 := by
    rw [hI,Finset.sum_insert (by simp <;> omega),Finset.sum_insert (by simp <;> omega),
      Finset.sum_insert (by simp <;> omega),Finset.sum_singleton]
    simpa only [Nat.add_assoc] using four_consecutive_sector_budget k
  rw [hS]
  exact (Finset.sum_le_sum hcap).trans hi

end TruthMines.FewDistances.ThreeDistance64
