module

public import TruthMines.DiffusionSingularity.Fill

@[expose] public noncomputable section

namespace TruthMines.DiffusionSingularity

open Form Site

inductive MainSlot where
  | drive | brake | slowFill | fastFill
  deriving DecidableEq

instance : Fintype MainSlot :=
  ⟨{.drive,.brake,.slowFill,.fastFill}, by intro i; cases i <;> simp⟩

open MainSlot
abbrev Channel := MainSlot ⊕ Aux
abbrev Species := Site Channel

theorem channel_card : Fintype.card Channel = 12 := by
  rw [Fintype.card_sum, Aux.cardinal, show Fintype.card MainSlot = 4 by decide]

theorem sum_channels (f : Channel → R) :
    ∑ i, f i = (f (.inl drive) + (f (.inl brake) + (f (.inl slowFill) +
      f (.inl fastFill)))) + ∑ j : Aux, f (.inr j) := by
  rw [Fintype.sum_sum_type,show (Finset.univ : Finset MainSlot) =
    {drive,brake,slowFill,fastFill} by rfl]
  simp

def profile : Species → Form
  | low | high => K 1
  | slot (.inl drive) => up
  | slot (.inl brake) => down
  | slot (.inl slowFill) => slow
  | slot (.inl fastFill) => fast
  | slot (.inr j) => j.prof

def diff : Species → ℝ
  | low | high => 1
  | slot (.inl drive) => 12
  | slot (.inl brake) => 1
  | slot (.inl slowFill) => 1/100
  | slot (.inl fastFill) => 100
  | slot (.inr j) => j.diff

lemma diff_pos (i : Species) : 0 < diff i := by
  match i with
  | low | high => exact zero_lt_one
  | slot (.inl j) => cases j <;> norm_num [diff]
  | slot (.inr j) => exact j.diff_pos

def group : Channel → Bool
  | .inl drive | .inl brake => true
  | .inl slowFill | .inl fastFill | .inr _ => false

def X (i : Species) := (profile i).val
def F (i : Species) := (profile i).residual (diff i)

lemma high_rate : highRate group F = surplus := by
  rw [highRate,sum_channels]
  simp only [group,ite_true,Bool.false_eq_true,ite_false,Finset.sum_const_zero,add_zero]
  rw [← add_assoc]
  rfl

private lemma aux_sum : (∑ j : Aux, j.prof.residual j.diff) =
    (Aux.aggregate Aux.prof).time - (Aux.aggregate fun j => K j.diff*j.prof).lap := by
  rw [Aux.aggregate_map time time_add, Aux.aggregate_map lap lap_add, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [lap_scale]; rfl

private lemma fill_sum : slow.residual (1/100) + fast.residual 100 =
    balanceMass.time - balanceFlux.lap := by
  unfold Form.residual
  rw [← resolve_mass time time_sub time_scale, ← resolve_flux lap lap_sub lap_scale]
  ring

theorem conservation : conserved F := by
  rw [conserved, sum_channels]
  change (K 1).residual 1 + (K 1).residual 1 +
    ((up.residual 12 + (down.residual 1 + (slow.residual (1/100) + fast.residual 100))) +
      ∑ j : Aux, j.prof.residual j.diff) = 0
  rw [aux_sum,fill_sum]
  simp only [Form.residual, balanceMass, balanceFlux, time_sub, lap_sub, time_add,
    lap_add, time_scale, lap_scale, compatibility, c_one]
  ring

def positiveCone := certificates Coord.n X

lemma box : Box positiveCone := by
  apply Aux.generate
  · exact ⟨Cert.coeff (fun n => exponent n - 0) (fun n => sub_nonneg.mpr (exponent_pos n).le),
      Cert.coeff (fun n => 1/1000000 - exponent n) (fun n => sub_nonneg.mpr (exponent_le n)),
      by norm_num⟩
  · exact fun i => Cert.coord (q := Coord.n) (X := X) (slot (.inr i))

private lemma slot_tests (i : Channel) :
    SlotTest positiveCone (1/100) (group i) (X (slot i)) (F (slot i)) := by
  match i with
  | .inr j => exact Aux.tests box j
  | .inl j =>
    left
    refine ⟨?_,box.bdd_residual _ _⟩
    cases j
    · exact box.up_bound.safe zero_lt_one
    · exact box.down_bound.safe (by norm_num)
    · exact box.slow_bound.safe zero_lt_one
    · exact box.fast_bound.safe zero_lt_one

theorem realize : ∃ e : Species → ℝ, (∀ j, 0 < e j) ∧ Can Coord.n X e F := by
  refine synthesize rfl rfl (by norm_num) conservation ?_ slot_tests
  rw [channel_card,high_rate]
  exact positiveCone.lower box.surplus_bound.lo (by norm_num)

/-- A single finite detailed-balanced network, chosen only after
the uniform polynomial degree is known. -/
theorem network :
    ∃ (n : ℕ) (e : Species → ℝ) (L : List (Exchange Species)),
      (∀ j, 0 < e j) ∧
      (∀ r ∈ L, r.balanced e ∧ r.src.length = order n + 1 ∧ r.dst.length = order n + 1) ∧
      ∀ p : Coord, p.n = n → ∀ i, field L (fun j => X j p) i = F i p := by
  obtain ⟨e,he,k,h⟩ := realize
  obtain ⟨L,hl,hf⟩ := h k (order k+1) (by unfold order; omega)
  exact ⟨k,e,L,he,hl,hf⟩

end TruthMines.DiffusionSingularity
