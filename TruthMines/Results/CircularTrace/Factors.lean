module

public import TruthMines.Results.CircularTrace.Iteration

/-!
# Centered triangular factors and products
-/

@[expose] public section

namespace TruthMines.Results.CircularTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {f g : Signal} {P Q : Experiment Bits} {σ τ : Sym}

lemma geometric_state {ι : Type} (hz : Disk a δ 1 z) (ha : 0 ≤ a) (ht : 0 ≤ δ) :
    State 0 δ 1 (fun x : List ι => z^x.length/4) := by
  let f (x : List ι) := (z^x.length-1)/2
  have hh : State 0 δ 1 f := by
    refine .step (hz.weaken le_rfl ha ht le_rfl) (by simp [f]) (fun b => ?_)
    have hu : ‖(z-1)/2‖ ≤ 1 := by
      rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num,div_le_iff₀ (by norm_num)]
      exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hz.unit ha])
    convert (State.scalar (ι := ι) (a := 0) (δ := δ) (r := 0) hu) using 1
    funext x
    simp only [f,List.length_append,List.length_singleton,pow_succ]
    ring
  convert hh.mix (State.scalar (c := 1) (by simp)) (α := 1/2) (β := 1/4)
    (by norm_num) using 1
  funext x
  unfold f
  ring

lemma total_state {F : AverageTrace.Mark} (hz : Disk a δ 1 z) (ha : 0 ≤ a) (ht : 0 ≤ δ)
    (hf : Live a δ r F) : State 0 δ (r+2) (totalMark z F) := by
  have hd : Disk 0 δ (r+2) 1 := ⟨by simp,by simp⟩
  refine .step hd (by simp [totalMark]) fun b => ?_
  have h := ((hf b).weaken le_rfl ha ht le_rfl).mul (geometric_state hz ha ht) le_rfl ht
  have hc : ‖(1:ℂ)/4^r‖ ≤ 1 := by
    rw [norm_div,norm_one,norm_pow,show ‖(4:ℂ)‖=4 by norm_num]
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  convert h.scale hc using 1
  funext x
  rw [total_append,weighted,pow_succ]
  field_simp
  ring

lemma state_product {T : Finset Bits} {F : Bits → Signal} (ht : 0 ≤ δ)
    (hf : ∀ v ∈ T, State 0 δ R (F v)) :
    State 0 δ (R*T.card) (fun x => ∏ v ∈ T, F v x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .scalar norm_one.le
  | @insert v T hv ih =>
    simp only [prod_insert hv,card_insert_of_notMem hv,Nat.mul_succ,add_comm (R*T.card)]
    exact (hf v (by simp)).mul (ih fun u hu => hf u (by simp [hu])) le_rfl ht

lemma centered_state (hf : State 0 δ r f) (hy : ‖f y‖ ≤ B) (hb : 1 ≤ B) :
    State 0 δ r (fun x => (f x-f y)/(2*B)) := by
  have hB : 0 < B := by linarith
  have hc : ‖(1:ℂ)/(2*B)‖+‖-(f y/(2*B))‖ ≤ 1 := by
    rw [norm_neg,norm_div,norm_div,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hB,norm_one,← add_div,
      div_le_iff₀ (by positivity)]
    linarith
  convert hf.mix (State.scalar (c := 1) norm_one.le) hc using 1
  funext x
  ring

end

end TruthMines.Results.CircularTrace
