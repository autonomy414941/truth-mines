module

public import TruthMines.Results.FewDistances.ThreeDistance64.AngularVariation
public import TruthMines.Results.FewDistances.ThreeDistance64.AngularBudget

/-! # The large-epsilon gap count follows by telescoping the hexagonal cost -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {r α β : ℝ} {lam : Fin 3 → ℝ}

/-- The largest admissible tilt along each translated side direction. -/
noncomputable def sideTiltRadius (lam : Fin 3 → ℝ) (α β : ℝ) (i : Fin 6) : ℝ :=
  min (lam (hexEdgeIndex i).1) (lam (hexEdgeIndex i).2)/max α β

theorem BipyramidBalance.sideTiltRadius_pos (B : BipyramidBalance P U D lam α β) (i : Fin 6) :
    0<sideTiltRadius lam α β i :=
  div_pos (lt_min (B.base_pos _) (B.base_pos _)) (B.up_pos.trans_le (le_max_left _ _))

theorem sideTiltRadius_opposite (lam : Fin 3 → ℝ) (α β : ℝ) (i : Fin 6) :
    sideTiltRadius lam α β (i+3)=sideTiltRadius lam α β i := by
  fin_cases i <;> simp [sideTiltRadius,hexEdgeIndex,min_comm]

private theorem half_budget_eq (B : BipyramidBalance P U D lam α β)
    (h01 : lam 0≤lam 1) (h12 : lam 1≤lam 2) :
    hexHalfBudget (fun i => 1+1/sideTiltRadius lam α β i)=
      3+max α β*(2/lam 0+1/lam 1) := by
  have hA : 0<max α β := B.up_pos.trans_le (le_max_left _ _)
  have hδ0 : sideTiltRadius lam α β 0=lam 0/max α β := by
    simp [sideTiltRadius,hexEdgeIndex,min_eq_left h01]
  have hδ1 : sideTiltRadius lam α β 1=lam 1/max α β := by
    simp [sideTiltRadius,hexEdgeIndex,min_eq_right h12]
  have hδ2 : sideTiltRadius lam α β 2=lam 0/max α β := by
    simp [sideTiltRadius,hexEdgeIndex,min_eq_right (h01.trans h12)]
  rw [hexHalfBudget,hδ0,hδ1,hδ2]
  field_simp [(B.base_pos 0).ne',(B.base_pos 1).ne',hA.ne'] <;> ring

private theorem phase_cost_sum_gap (f : ℕ → ℝ) (n : ℕ) :
    (∑ i∈Finset.range n,(f (i+1)-f i))=f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

/-- Any forward half-turn in the large-epsilon regime permits at
most twenty-three neighboring gaps, a complete turn at most
forty-seven. The inputs are the two tilted signs per side and the
norm gap between neighboring directions. -/
theorem large_epsilon_gap_count
    (M : EquilateralBipyramid P U D r) (B : BipyramidBalance P U D lam α β)
    (hε : 5/33≤lam 0) (h01 : lam 0≤lam 1) (h12 : lam 1≤lam 2)
    (n m : ℕ) (hm : m=1 ∨ m=2) (phase height : ℕ → ℝ)
    (hNonneg : ∀ i≤n,0≤phase i)
    (hSpan : phase n-phase 0≤3*m)
    (hForward : ∀ i<n, phase i<phase (i+1) ∧ phase (i+1)-phase i<3)
    (hTilt : ∀ i<n,∀ s : Fin 6,
      0≤tiltedTurn (sideTiltRadius lam α β s • hexSideStep s)
        (liftedHexPhase (phase i)) (liftedHexPhase (phase (i+1))) (height i) (height (i+1)) ∧
      0≤tiltedTurn ((-sideTiltRadius lam α β s) • hexSideStep s)
        (liftedHexPhase (phase i)) (liftedHexPhase (phase (i+1))) (height i) (height (i+1)))
    (hGap : ∀ i<n,r/2≤‖physicalHexLift P U D (liftedHexPhase (phase (i+1))) (height (i+1))-
      physicalHexLift P U D (liftedHexPhase (phase i)) (height i)‖) :
    n ≤ (if m = 1 then 23 else 47) := by
  let δ := sideTiltRadius lam α β
  let w (i : Fin 6) := 1+1/δ i
  let f (i : ℕ) := hexWeightPotential w (phase i)
  have hw (i : Fin 6) : 0≤w i := by have h := B.sideTiltRadius_pos i; unfold w δ; positivity
  have hw3 (i : Fin 6) : w (i+3)=w i := by
    simp only [w,δ,sideTiltRadius_opposite lam α β]
  have hs := B.base_sum
  rw [Fin.sum_univ_three] at hs
  have hA : max α β≤lam 0+lam 1 := max_le (by linarith only [hs,B.apex_sum,B.base_le_down 2])
    (by linarith only [hs,B.apex_sum,B.base_le_up 2])
  have hl : 2*lam 1≤1-lam 0 := by linarith only [hs,h12]
  have hcap : hexHalfBudget w≤837/70 := by
    change hexHalfBudget (fun i => 1+1/sideTiltRadius lam α β i)≤837/70
    rw [half_budget_eq B h01 h12]
    exact large_epsilon_half_turn_budget hε (by linarith only [hs,h01,h12]) h01 hl hA
  have hEach (i : ℕ) (hi : i∈Finset.range n) : r/2≤r*(f (i+1)-f i) := by
    have hlt := Finset.mem_range.mp hi
    exact (hGap i hlt).trans (norm_change_across_hex_sides M (hNonneg i hlt.le)
      (hForward i hlt).1 (hForward i hlt).2 δ B.sideTiltRadius_pos (hTilt i hlt))
  have hsum : (∑ i∈Finset.range n,(r/2))≤∑ i∈Finset.range n,r*(f (i+1)-f i) :=
    Finset.sum_le_sum hEach
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum,phase_cost_sum_gap] at hsum
  rw [show (n:ℝ)*(r/2)=r*((n:ℝ)/2) by ring] at hsum
  have hN := le_of_mul_le_mul_left hsum M.pos
  rcases hm with rfl|rfl
  · simp only [if_true]
    have hh := hexWeightPotential_half_bound hw hw3 (hNonneg 0 (Nat.zero_le _))
      (hNonneg n le_rfl) (by simpa using hSpan)
    by_contra! hn
    have hN24 : (24:ℝ)≤n := by exact_mod_cast (show 24≤n by omega)
    change (n:ℝ)/2≤hexWeightPotential w (phase n)-hexWeightPotential w (phase 0) at hN
    linarith only [hN,hh,hcap,hN24]
  · simp only [show (2:ℕ)≠1 by decide,ite_false]
    have hh := hexWeightPotential_full_bound hw hw3 (hNonneg 0 (Nat.zero_le _))
      (hNonneg n le_rfl) (by norm_num at hSpan ⊢; exact hSpan)
    by_contra! hn
    have hN48 : (48:ℝ)≤n := by exact_mod_cast (show 48≤n by omega)
    change (n:ℝ)/2≤hexWeightPotential w (phase n)-hexWeightPotential w (phase 0) at hN
    linarith only [hN,hh,hcap,hN48]

end TruthMines.FewDistances.ThreeDistance64
