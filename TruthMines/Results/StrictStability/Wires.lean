module

public import TruthMines.Results.StrictStability.Packets
public import TruthMines.Results.StrictStability.RationalClock

/-! Independent clocks advance at the positive rates of a packet.
Their tensor product is indexed by the product of the state sets. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

open Matrix Real

variable {E I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]

def wires (A : I → Matrix U U ℚ) : Matrix (I → U) (I → U) ℚ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

omit [DecidableEq U] in
theorem wires_mul (A B : I → Matrix U U ℚ) :
    wires (fun i => A i * B i) = wires A * wires B := by
  ext x y
  simp only [wires,Matrix.mul_apply,Matrix.of_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

omit [DecidableEq I] [Fintype U] in
theorem wires_one : wires (fun _ : I => (1 : Matrix U U ℚ)) = 1 := by
  ext x y
  simp only [wires,Matrix.of_apply,Matrix.one_apply,Fintype.prod_boole,funext_iff]

variable (D : Device E I) (A : ClockMatrix U)

def payload (p : Packet D) : Matrix (I → U) (I → U) ℚ :=
  wires (fun i => wordProd A.letters (portion D p i))

theorem payload_prod (w : List (Packet D)) :
    wordProd (payload D A) w = wires (fun i => wordProd A.letters (tape D w i)) := by
  induction w with
  | nil => simp only [wordProd_nil,tape_nil,wires_one]
  | cons p w ih =>
    simp only [wordProd_cons,ih,tape_cons,wordProd_append,wires_mul,payload]

theorem payload_entry (w : List (Packet D)) (x y : I → U) :
    |(wordProd (payload D A) w x y:ℝ)| =
      ∏ i, |(wordProd A.letters (tape D w i) (x i) (y i):ℝ)| := by
  rw [payload_prod,wires,Matrix.of_apply,Rat.cast_prod,Finset.abs_prod]

theorem payload_upper (w : List (Packet D)) (hw : w ≠ []) (x y : I → U) :
    |(wordProd (payload D A) w x y:ℝ)| ≤
      exp (Fintype.card I*A.R + 210*∑ i, energy A.s (tape D w i)) := by
  rw [payload_entry]
  calc
    _ ≤ ∏ i, exp (A.R + 210*energy A.s (tape D w i)) := by
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ =>
        A.upper _ (tape_ne D hw i) _ _)
    _ = _ := by
      rw [←exp_sum,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul]

def threshold (I : Type) [Fintype I] (A : ClockMatrix U) : ℝ :=
  exp (Fintype.card I * (-A.R - 210*(26 * (budget A.C A.B * A.s))))

theorem payload_witness (w : List (Packet D)) (hw : w ≠ [])
    (hl : ∀ i, ∀ n, Legal n (tape D w i)) :
    ∃ x y, threshold I A ≤ |(wordProd (payload D A) w x y:ℝ)| := by
  choose x y hxy using fun i => A.witness (tape D w i) (tape_ne D hw i)
  refine ⟨x,y,?_⟩
  rw [payload_entry]
  let r := -A.R - 210*(26 * (budget A.C A.B * A.s))
  have he : threshold I A = ∏ _i : I, exp r := by
    rw [←exp_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rfl
  rw [he]
  refine Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) ?_
  intro i _
  refine (exp_le_exp.mpr ?_).trans (hxy i)
  have hh := A.fine.legal_lower (tape D w i) Nat.lt_two_pow_self.le (hl i _)
  unfold r
  linarith

def floorScore (I : Type) [Fintype I] (A : ClockMatrix U) (ε : ℝ) :=
  (log ε - Fintype.card I * A.R) / 210 - Fintype.card I * (budget A.C A.B * A.s)

theorem payload_high (w : List (Packet D)) (hw : w ≠ []) (x y : I → U) {ε : ℝ}
    (hε : 0 < ε) (he : ε ≤ |(wordProd (payload D A) w x y:ℝ)|) (i : I) :
    floorScore I A ε ≤ energy A.s (tape D w i) := by
  have hh := he.trans (payload_upper D A w hw x y)
  rw [←exp_log hε,exp_le_exp] at hh
  have ht := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => budget A.C A.B * A.s - energy A.s (tape D w j))
    (fun j _ => sub_nonneg.mpr (A.fine.upper _)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  have hb := A.fine.budget_pos
  have hs := A.fine.pos
  unfold floorScore
  linarith [show 0 ≤ budget A.C A.B * A.s by positivity]

end TruthMines.Results.StrictStability
