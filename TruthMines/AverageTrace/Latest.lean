module

public import TruthMines.AverageTrace.Localized

/-!
# Expanding products by the latest marked letter
-/

@[expose] public section

namespace TruthMines.AverageTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace
open scoped ComplexConjugate

variable {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : Bits → ℂ} {α β γ : ℂ}
variable {P Q : Mark}
variable {W : ℕ → ℝ}
variable {S U : List Tone} {T : Tone}

structure Gate where
  tone : Tone
  inclusive : Bool

def Gate.len (g : Gate) (j : ℕ) := if g.inclusive then j+1 else j

lemma Gate.bounds (g : Gate) (j : ℕ) : j ≤ g.len j ∧ g.len j ≤ j+1 := by
  unfold Gate.len
  split <;> omega

def sides (U S : List Tone) : List Gate :=
  U.map (fun T => ⟨T,false⟩) ++ S.map (fun T => ⟨T,true⟩)

def gates (W : ℕ → ℝ) (x : Bits) (j : ℕ) (G : List Gate) :=
  (G.map (fun g => g.tone.value W x (g.len j))).prod

def latest (W : ℕ → ℝ) (x : Bits) (N : ℕ) (T : Tone) (G : List Gate) :=
  ∑ j ∈ range N, T.term W x j * gates W x j G

def changeSum (W : ℕ → ℝ) (x : Bits) (N : ℕ) (U S : List Tone) :=
  ∑ j ∈ range N, values W x j U * (values W x (j+1) S - values W x j S)

lemma gates_sides (W : ℕ → ℝ) (x : Bits) (j : ℕ) (U S : List Tone) :
    gates W x j (sides U S) = values W x j U * values W x (j+1) S := by
  simp [sides,gates,values,Function.comp_def,Gate.len]

lemma change_cons (W : ℕ → ℝ) (x : Bits) (N : ℕ) (U S : List Tone) (T : Tone) :
    changeSum W x N U (T::S) = latest W x N T (sides U S) + changeSum W x N (T::U) S := by
  rw [changeSum,latest,changeSum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [gates_sides]
  simp only [values,List.map_cons,List.prod_cons,
    show T.value W x (j+1) = T.value W x j + T.term W x j from sum_range_succ _ _]
  ring

lemma change_empty (W : ℕ → ℝ) (x y : Bits) (N : ℕ) (S : List Tone) :
    changeSum W x N [] S - changeSum W y N [] S = values W x N S - values W y N S := by
  have he (w : Bits) : changeSum W w N [] S = values W w N S - values W w 0 S := by
    unfold changeSum
    simp_rw [show ∀ j, values W w j [] = 1 from fun _ => rfl,one_mul]
    exact sum_range_sub (fun j => values W w j S) N
  rw [he,he,show values W x 0 S = values W y 0 S by simp [values,Tone.value]]
  ring

def groupPhase (T : Tone) (G : List Gate) :=
  T.phase * phaseProd (G.map Gate.tone)

lemma latest_choice (hU : ∀ T ∈ U, Tone.Valid a δ r T) (hS : ∀ T ∈ S, Tone.Valid a δ r T)
    (h : S.length*t < ‖changeSum W x N U S - changeSum W y N U S‖) :
    ∃ (T : Tone) (G : List Gate), G.length+1 = U.length+S.length ∧
      Tone.Valid a δ r T ∧ (∀ g ∈ G, Tone.Valid a δ r g.tone) ∧
      groupPhase T G = phaseProd U * phaseProd S ∧
      t < ‖latest W x N T G - latest W y N T G‖ := by
  induction S generalizing U with
  | nil => simp [changeSum,values] at h
  | cons T S ih =>
    have hT := hS T (by simp)
    have hS' : ∀ T ∈ S, Tone.Valid a δ r T := fun _ h => hS _ (List.mem_cons_of_mem _ h)
    by_cases ht : t < ‖latest W x N T (sides U S) - latest W y N T (sides U S)‖
    · refine ⟨T,sides U S,by simp [sides,Nat.add_assoc],hT,?_,?_,ht⟩
      · intro g hg
        simp only [sides,List.mem_append,List.mem_map] at hg
        rcases hg with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
        · exact hU _ ht
        exact hS' _ ht
      simp [sides,groupPhase,phaseProd,Function.comp_def]
      ring
    rw [change_cons,change_cons,add_sub_add_comm,List.length_cons,Nat.cast_succ] at h
    have hh := h.trans_le (norm_add_le _ _)
    obtain ⟨u,G,hl,hv,hg,hp,he⟩ := ih (U := T::U)
      (by simpa using And.intro hT hU) hS' (by linarith)
    refine ⟨u,G,by simp only [List.length_cons] at *; omega,hv,hg,?_,he⟩
    rw [hp]
    simp [phaseProd]
    ring

structure ValidGroup (a b δ : ℝ) (r : ℕ) (T : Tone) (G : List Gate) : Prop where
  short : G.length+1 ≤ 4
  anchor : Tone.Valid a δ r T
  earlier : ∀ g ∈ G, Tone.Valid a δ r g.tone
  freq : ‖1-groupPhase T G‖ ≤ b

lemma Detect.latest_gap (h : Detect W x y N a b δ r L) (hL : 10 ≤ L) :
    ∃ (T : Tone) (G : List Gate), ValidGroup a b δ r T G ∧
      exp (-(201*L)) < ‖latest W x N T G - latest W y N T G‖ := by
  obtain ⟨S,hs,hS,hf,hg⟩ := h
  have hh : S.length*exp (-(201*L)) < ‖changeSum W x N [] S - changeSum W y N [] S‖ := by
    rw [change_empty]
    refine lt_of_le_of_lt (times_exp ?_) hg
    have hu : (S.length:ℝ) ≤ 4 := by exact_mod_cast hs
    linarith
  obtain ⟨T,G,hl,hT,hG,he,hu⟩ := latest_choice (by simp) hS hh
  simp only [List.length_nil,zero_add] at hl
  simp only [phaseProd,List.map_nil,List.prod_nil,one_mul] at he
  exact ⟨T,G,⟨hl.le.trans hs,hT,hG,by rw [he]; exact hf⟩,hu⟩

lemma ValidGroup.unit {G : List Gate} (h : ValidGroup a b δ r T G) :
    ‖groupPhase T G‖ = 1 := by
  rw [groupPhase,norm_mul,h.anchor.2.1,one_mul]
  have hv := h.earlier
  clear h
  induction G with
  | nil => simp [phaseProd]
  | cons g G ih =>
    rw [List.map_cons,show phaseProd (g.tone::G.map Gate.tone) =
      g.tone.phase * phaseProd (G.map Gate.tone) from rfl,norm_mul,
      (hv g (by simp)).2.1,one_mul]
    exact ih fun u hu => hv _ (List.mem_cons_of_mem _ hu)

lemma gates_common (h : Pairing x y N d) (hi : i < d) (W : ℕ → ℝ) (G : List Gate) :
    gates W x i G = gates W y i G := by
  suffices hh : ∀ g : Gate, g.tone.value W x (g.len i) = g.tone.value W y (g.len i) by
    simp only [gates,hh]
  intro g
  apply sum_congr rfl
  intro j hj
  have hu := (mem_range.mp hj).trans_le (g.bounds i).2
  rw [Tone.term,Tone.term,readAt_common h.split _ (show j < d by omega)]

end

end TruthMines.AverageTrace
