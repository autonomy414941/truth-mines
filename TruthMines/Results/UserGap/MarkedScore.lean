module

public import TruthMines.Results.UserGap.Marks

/-!
# Conditional scores on the forced and free coordinates
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.UserGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder
open TruthMines.Core.InformationTheory.ExponentialPacking

def improvement (h : ℕ) := slope h*(1-q h)-loss h

variable {h n : ℕ} {R : Fin h → Type} {β : ℝ}

theorem improvement_pos (hh : 3 ≤ h) : 0 < improvement h := sub_pos.mpr (margin hh)

def localScore (m : Mark) (u : ℝ) (k : Count h) : ℝ :=
  match m with
  | none => biasScore u k
  | some _ => -(h * log 2)

def promised (m : Mark) (x : Word h) :=
  -benchmark h+slope h*(q h-flag x)+improvement h * marked m

variable (X : Books R n)

def charge (m : labels n) (z : Messages R) :=
  -(n*benchmark h)-slope h*dev X z+improvement h*markCount m

theorem charge_eq (m : labels n) (z : Messages R) :
    charge X m z = ∑ j, promised (m j) (column X z j) := by
  simp only [charge,dev,constants,markCount,promised,sum_add_distrib,← mul_sum,
    sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def sumScore (m : labels n) (s : Word h) (u : Fin n → ℝ) (z : Messages R) :=
  ∑ j, localScore (m j) (u j) (readout (orient X s) z j)

variable [∀ i, Fintype (R i)] (p : Law (Messages R)) (m : labels n)

def params (s : Word h) (j : Fin n) := parameter p (fun z ↦ column X z j) s

private theorem slot (hh : 3 ≤ h) (hp : Separates p.w)
    (hs : ∀ z, 0 < p.w z → raw X β m z ≠ 0) (j : Fin n) :
    p.mean (fun z ↦ promised (m j) (column X z j)) ≤
      (U h).mean (fun s ↦ p.mean (fun z ↦ localScore (m j)
        (params X p s j) (readout (orient X s) z j))) := by
  cases e : m j with
  | none =>
    simp only [promised,marked,mul_zero,add_zero,Law.add,Law.mul,Law.const,
      Law.sub,localScore]
    exact independent_score p X j hh hp
  | some b =>
    simp only [localScore,Law.const]
    apply p.mean_le
    intro z hz
    rw [promised,forced X (hs z hz) e, flag_flat (by omega),marked,
      improvement,loss]
    exact le_of_eq (by ring)

theorem score_exists (hh : 3 ≤ h) (hp : Separates p.w)
    (hs : ∀ z, 0 < p.w z → raw X β m z ≠ 0) :
    ∃ (s : Word h) (u : Fin n → ℝ), p.mean (charge X m) ≤ p.mean (sumScore X m s u) := by
  obtain ⟨s,he⟩ := exists_above (U h) (fun s ↦ p.mean (sumScore X m s (params X p s)))
  refine ⟨s,params X p s,le_trans ?_ he⟩
  have hc : charge X m = fun z ↦ ∑ j, promised (m j) (column X z j) := funext (charge_eq X m)
  rw [hc]
  unfold sumScore
  simp only [Law.sum_mean]
  exact sum_le_sum fun j _ ↦ slot X p m hh hp hs j

end TruthMines.Results.UserGap
