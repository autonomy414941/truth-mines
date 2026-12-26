module

public import TruthMines.Results.ErasureGap.Binary
public import TruthMines.Results.ErasureGap.Stability
public import TruthMines.Core.InformationTheory.ExponentialPacking

/-!
# The Shannon bound for an injective agreement channel
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ErasureGap

open Finset Function Real
open scoped Classical

open ErasureMAC

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.ExponentialPacking

variable {Ω C I : Type} [Fintype Ω] [Fintype C]

theorem info_sum (p : Law Ω) (f : Ω → C) :
    p.info f = ∑ c, negMulLog (p.cell f c) :=
  p.info_eq_sum_negMulLog f

theorem info_bound [Fintype I] (p : Law Ω) {f : Ω → I → C} (hf : Injective f) :
    p.entropy ≤ ∑ i, p.info (fun z ↦ f z i) := by
  let w (i : I) := p.cell (fun z ↦ f z i)
  have he := pack f hf w (fun _ _ ↦ p.cell_nonneg _ _) (fun _ ↦ 1)
    (fun _ ↦ (p.observe _).total.le)
  rw [prod_const_one] at he
  refine (p.gibbs _ (fun z ↦ prod_nonneg fun i _ ↦ p.cell_nonneg _ _) he
    (fun z hz ↦ prod_pos fun i _ ↦ p.cell_pos _ hz)).trans_eq ?_
  unfold Law.info
  rw [← p.sum_mean univ (fun z i ↦ -log (w i (f z i)))]
  apply p.congr
  intro z hz
  rw [sum_neg_distrib,log_prod (fun i _ ↦ (p.cell_pos (fun a ↦ f a i) hz).ne')]

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

def mass (f : A → C) := (Law.uniform A).cell f

theorem mass_law (f : A → C) : IsLaw (mass f) :=
  ⟨(Law.uniform A).cell_nonneg f,((Law.uniform A).observe f).total⟩

omit [Fintype C] in
private theorem some_iff {a b c : C} : channel a b = some c ↔ a = c ∧ b = c := by
  by_cases h : a = b
  · simp [channel,h]
  simp [channel,h]
  exact fun ha hb ↦ h (ha.trans hb.symm)

omit [Fintype C] in
theorem agreement_mass (f : A → C) (g : B → C) (c : C) :
    mass (fun z : A × B ↦ channel (f z.1) (g z.2)) (some c) = mass f c * mass g c := by
  simp only [mass,Law.cell,sum_filter,Law.uniform,Fintype.card_prod,Nat.cast_mul,
    Fintype.sum_prod_type,some_iff,sum_mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases h : f a = c <;> by_cases k : g b = c <;> simp [h,k,mul_comm]

theorem row_info (f : A → C) (g : B → C) :
    (Law.uniform (A × B)).info (fun z ↦ channel (f z.1) (g z.2)) =
    agreement (mass f) (mass g) := by
  let h (z : A × B) := channel (f z.1) (g z.2)
  have hs := (mass_law h).2
  rw [Fintype.sum_option] at hs
  have he : mass h none = 1 - ∑ c, mass f c * mass g c := by
    simp only [h,agreement_mass] at hs
    exact eq_sub_of_add_eq hs
  rw [info_sum,Fintype.sum_option]
  change negMulLog (mass h none) + (∑ c, negMulLog (mass h (some c))) = _
  rw [he]
  simp only [agreement,h,agreement_mass]

variable [Fintype I] {X : A → I → C} {Y : B → I → C}

def rowEntropy (X : A → I → C) (Y : B → I → C) (i : I) :=
  agreement (mass (fun a ↦ X a i)) (mass (fun b ↦ Y b i))

theorem entropy_log (hd : Injective (output X Y)) :
    log (Fintype.card (A × B)) ≤ ∑ i, rowEntropy X Y i := by
  rw [← Law.entropy_uniform]
  exact (info_bound _ hd).trans_eq (sum_congr rfl fun i _ ↦
    row_info (fun a ↦ X a i) (fun b ↦ Y b i))

end TruthMines.Results.ErasureGap
