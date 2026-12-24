module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.AdditionLaw

/-!
# Translation of the graph closure and its vertical torsion

It is enough to know that one projective fibre is finite. Translation
first by graph points and then by arbitrary closure points shows
that a single positive integer kills the vertical part.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Graph

open Finset MvPolynomial

variable {I J K : Type}

variable {A B T : Type} [Fintype I] [Fintype J] [Fintype K]
variable {P : Coordinates I A} {Q : Coordinates J B} {U : Coordinates K T}

variable [AddCommGroup A] [AddCommGroup B]

theorem Algebraic.shift {R : A → B → Prop} (hr : Algebraic P Q R)
    (hp : ProjectiveGroup P) (hq : ProjectiveGroup Q) (u : A) (v : B) :
    Algebraic P Q (fun a b => R (a+u) (b+v)) := by
  apply (((hp.translate u).comp hr hp.sep).comp (hq.translate v).swap hq.sep).congr
  intro a b
  simp

variable {f : A →+ B} {x a : A} {y b : B}

theorem envelope_translate (hp : ProjectiveGroup P) (hq : ProjectiveGroup Q)
    (h : envelope P Q f x y) (a : A) : envelope P Q f (x+a) (y+f a) := by
  have he := envelope_closed hp.closed hq.closed f
  apply envelope_min hp.sep hq.sep (he.shift hp hq a (f a)) _ h
  intro t
  rw [← map_add]
  exact envelope_mem _ _ _ _

theorem envelope_add (hp : ProjectiveGroup P) (hq : ProjectiveGroup Q)
    (h : envelope P Q f x y) (g : envelope P Q f a b) :
    envelope P Q f (x+a) (y+b) := by
  have he := envelope_closed hp.closed hq.closed f
  apply envelope_min hp.sep hq.sep (he.shift hp hq a b) _ h
  intro t
  rw [add_comm t,add_comm (f t)]
  exact envelope_translate hp hq g t

def vertical (P : Coordinates I A) (Q : Coordinates J B) (f : A →+ B) :=
  {b | envelope P Q f 0 b}

theorem envelope_sub (hp : ProjectiveGroup P) (hq : ProjectiveGroup Q)
    (h : envelope P Q f x y) : y - f x ∈ vertical P Q f := by
  simpa only [add_neg_cancel,map_neg,sub_eq_add_neg,vertical,Set.mem_ofPred_eq] using
    envelope_translate hp hq h (-x)

theorem vertical_finite (hp : ProjectiveGroup P) (hq : ProjectiveGroup Q)
    (h : ∃ a : A, {b | envelope P Q f a b}.Finite) : (vertical P Q f).Finite := by
  obtain ⟨a,ha⟩ := h
  apply ha.of_injOn (f := fun b => b + f a)
  · intro b hb
    simpa only [zero_add,Set.mem_ofPred_eq] using
      (envelope_translate hp hq (show envelope P Q f 0 b from hb) a)
  · exact fun _ _ _ _ h => add_right_cancel h

theorem vertical_nsmul (hp : ProjectiveGroup P) (hq : ProjectiveGroup Q)
    (h : b ∈ vertical P Q f) (n : ℕ) : n • b ∈ vertical P Q f := by
  induction n with
  | zero =>
    simpa only [zero_smul,vertical,Set.mem_ofPred_eq,map_zero] using envelope_mem P Q f 0
  | succ n ih =>
    rw [succ_nsmul]
    simpa only [zero_add,vertical,Set.mem_ofPred_eq] using
      envelope_add hp hq (show envelope P Q f 0 (n • b) from ih) (show envelope P Q f 0 b from h)

theorem vertical_exponent (hp : ProjectiveGroup P) (hq : ProjectiveGroup Q)
    (hs : (vertical P Q f).Finite) :
    ∃ N : ℕ, 0 < N ∧ ∀ b ∈ vertical P Q f, N • b = 0 := by
  have hu (b : B) (h : b ∈ vertical P Q f) : ∃ n : ℕ, 0 < n ∧ n • b = 0 := by
    let := hs.fintype
    obtain ⟨u,v,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => (⟨n • b,vertical_nsmul hp hq h n⟩ : ↥(vertical P Q f)))
    have e : u • b = v • b := congrArg Subtype.val he
    rcases lt_or_gt_of_ne hn with huv|hvu
    · exact ⟨v-u,Nat.sub_pos_of_lt huv,by rw [sub_nsmul b huv.le,e,add_neg_cancel]⟩
    · exact ⟨u-v,Nat.sub_pos_of_lt hvu,by rw [sub_nsmul b hvu.le,e,add_neg_cancel]⟩
  refine Set.Finite.induction_on_subset
    (motive := fun s _ => ∃ N : ℕ, 0 < N ∧ ∀ b ∈ s, N • b = 0) _ hs
    ⟨1,one_pos,by simp⟩ ?_
  · intro b s hb _ _ ih
    obtain ⟨n,hn,en⟩ := hu b hb
    obtain ⟨m,hm,em⟩ := ih
    refine ⟨n*m,Nat.mul_pos hn hm,fun c hc => ?_⟩
    rcases Set.mem_insert_iff.mp hc with rfl|h
    · rw [mul_nsmul,en,smul_zero]
    · rw [mul_nsmul',em _ h,smul_zero]

end Graph

end

end TruthMines.MixedRamification
