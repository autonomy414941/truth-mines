module

public import TruthMines.Results.FewDistances.ThreeDistance64.HexLiftPhase
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The piecewise linear angular cost telescopes exactly -/

@[expose] public section

open scoped BigOperators

namespace TruthMines.FewDistances.ThreeDistance64

/-- Cumulative cost up to the start of a natural-numbered side. -/
noncomputable def hexWeightPrefix (w : Fin 6 → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n,w (Fin.ofNat 6 i)

/-- The affine extension of the prefix costs on each side. -/
noncomputable def hexWeightPotential (w : Fin 6 → ℝ) (x : ℝ) : ℝ :=
  hexWeightPrefix w ⌊x⌋₊+(x-⌊x⌋₊)*w (Fin.ofNat 6 ⌊x⌋₊)

theorem hexWeightPrefix_succ (w : Fin 6 → ℝ) (n : ℕ) :
    hexWeightPrefix w (n+1)=hexWeightPrefix w n+w (Fin.ofNat 6 n) :=
  Finset.sum_range_succ _ _

theorem hexWeightPotential_on_closed_side (w : Fin 6 → ℝ) (n : ℕ)
    {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    hexWeightPotential w ((n:ℝ)+t)=hexWeightPrefix w n+t*w (Fin.ofNat 6 n) := by
  rcases lt_or_eq_of_le ht' with ht''|rfl
  · have hF : ⌊(n:ℝ)+t⌋₊=n :=
      (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith only [ht],by linarith only [ht'']⟩
    simp only [hexWeightPotential,hF,add_sub_cancel_left]
  · have hF : ⌊(n:ℝ)+1⌋₊=n+1 := by rw [← Nat.cast_one,← Nat.cast_add,Nat.floor_natCast]
    rw [hexWeightPotential,hF,Nat.cast_add,Nat.cast_one,sub_self,zero_mul,add_zero,
      hexWeightPrefix_succ,one_mul]

private theorem hexWeightPrefix_mono {w : Fin 6 → ℝ} (hW : ∀ i,0≤w i) :
    Monotone (hexWeightPrefix w) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [hexWeightPrefix_succ]
  exact le_add_of_nonneg_right (hW _)

theorem hexWeightPotential_monoOn {w : Fin 6 → ℝ} (hW : ∀ i,0≤w i) :
    MonotoneOn (hexWeightPotential w) (Set.Ici (0:ℝ)) := by
  intro x hx y hy hxy
  have hx0 : 0≤x := hx
  have hy0 : 0≤y := hy
  let i := ⌊x⌋₊
  let j := ⌊y⌋₊
  have hij : i≤j := Nat.floor_mono hxy
  rcases eq_or_lt_of_le hij with he|he
  · change hexWeightPrefix w i+(x-i)*w (Fin.ofNat 6 i)≤
      hexWeightPrefix w j+(y-j)*w (Fin.ofNat 6 j)
    rw [he]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (sub_le_sub_right hxy _) (hW _))
  · have hxt : x-(i:ℝ)≤1 := by have ht := Nat.lt_floor_add_one x; change x < (i:ℝ) + 1 at ht; linarith only [ht]
    have hyt : 0≤y-(j:ℝ) := sub_nonneg.mpr (Nat.floor_le hy0)
    calc
      _ ≤ hexWeightPrefix w i+w (Fin.ofNat 6 i) := by
        change hexWeightPrefix w i+(x-i)*w (Fin.ofNat 6 i)≤_
        have H := mul_le_mul_of_nonneg_right hxt (hW (Fin.ofNat 6 i))
        rw [one_mul] at H
        exact add_le_add (le_refl _) H
      _ = hexWeightPrefix w (i+1) := (hexWeightPrefix_succ w i).symm
      _ ≤ hexWeightPrefix w j := hexWeightPrefix_mono hW he
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hyt (hW _))

private theorem weight_period_three {w : Fin 6 → ℝ} (hW : ∀ i,w (i+3)=w i) (n : ℕ) :
    w (Fin.ofNat 6 (n+3))=w (Fin.ofNat 6 n) := by
  have he : Fin.ofNat 6 (n+3)=Fin.ofNat 6 n+3 := by
    apply Fin.ext
    change (n+3)%6=(n%6+3)%6
    omega
  rw [he,hW]

def hexHalfBudget (w : Fin 6 → ℝ) : ℝ := w 0+w 1+w 2

theorem hexWeightPrefix_add_three {w : Fin 6 → ℝ} (hW : ∀ i,w (i+3)=w i) (n : ℕ) :
    hexWeightPrefix w (n+3)=hexWeightPrefix w n+hexHalfBudget w := by
  induction n with
  | zero =>
    change hexWeightPrefix w (2+1)=hexWeightPrefix w 0+hexHalfBudget w
    rw [hexWeightPrefix_succ w 2,hexWeightPrefix_succ w 1,hexWeightPrefix_succ w 0]
    change (0+w 0+w 1+w 2)=0+(w 0+w 1+w 2)
    ring
  | succ n ih =>
    rw [show n+1+3=(n+3)+1 by omega,hexWeightPrefix_succ,weight_period_three hW n,
      ih,hexWeightPrefix_succ]
    ring

theorem hexWeightPotential_add_three {w : Fin 6 → ℝ} (hW : ∀ i,w (i+3)=w i)
    {x : ℝ} (hx : 0≤x) : hexWeightPotential w (x+3)=hexWeightPotential w x+hexHalfBudget w := by
  have hf : ⌊x+3⌋₊=⌊x⌋₊+3 := Nat.floor_add_natCast hx _
  unfold hexWeightPotential
  rw [hf,hexWeightPrefix_add_three hW,weight_period_three hW,Nat.cast_add]
  push_cast
  ring

/-- The total cost of a forward interval of length at most three
is bounded by the three opposite-side-pair contributions. -/
theorem hexWeightPotential_half_bound {w : Fin 6 → ℝ}
    (hN : ∀ i,0≤w i) (hW : ∀ i,w (i+3)=w i) {x y : ℝ}
    (hx : 0≤x) (hy : 0≤y) (h : y-x≤3) :
    hexWeightPotential w y-hexWeightPotential w x≤hexHalfBudget w := by
  have hmon := hexWeightPotential_monoOn hN hy (show 0≤x+3 by linarith only [hx])
    (show y≤x+3 by linarith only [h])
  rw [hexWeightPotential_add_three hW hx] at hmon
  linarith only [hmon]

/-- A complete turn has twice the half-turn budget. -/
theorem hexWeightPotential_full_bound {w : Fin 6 → ℝ}
    (hN : ∀ i,0≤w i) (hW : ∀ i,w (i+3)=w i) {x y : ℝ}
    (hx : 0≤x) (hy : 0≤y) (h : y-x≤6) :
    hexWeightPotential w y-hexWeightPotential w x≤2*hexHalfBudget w := by
  have h6 : hexWeightPotential w (x+6)=hexWeightPotential w x+hexHalfBudget w+hexHalfBudget w := by
    rw [show x+6=(x+3)+3 by ring,hexWeightPotential_add_three hW (by linarith only [hx]),
      hexWeightPotential_add_three hW hx]
  have hmon := hexWeightPotential_monoOn hN hy (show 0≤x+6 by linarith only [hx])
    (show y≤x+6 by linarith only [h])
  linarith only [h6,hmon]

end TruthMines.FewDistances.ThreeDistance64
