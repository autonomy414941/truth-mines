import TruthMines.TwoCycleReset.Rotations
import TruthMines.TripleRendezvous.Plateau

/-!
# Detecting variation of a weighted count

This is the strictness part of the weighted extension method. The
first n translates of a rational row detect any change that can occur
under words of arbitrary length. A reset makes an intermediate value
impossible.
-/

open Finset TruthMines.CernyCubicResetBound TruthMines.TripleRendezvous

namespace TruthMines.TwoCycleReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {X Y F : Finset Q} {N M v : ℕ}

def weight (X Y : Finset Q) (N M : ℕ) (x : Q) : ℚ :=
  (if x ∈ X then (N:ℚ) else 0) + (if x ∈ Y then (M:ℚ) else 0)

omit [Fintype Q] in
lemma weight_sum (X Y F : Finset Q) (N M : ℕ) :
    ∑ x ∈ F, weight X Y N M x = score N M #(X ∩ F) #(Y ∩ F) := by
  simp only [weight,sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,
    nsmul_eq_mul,score,Nat.cast_add,Nat.cast_mul]
  rw [inter_comm F X,inter_comm F Y]
  ring

private lemma sum_push (A : Automaton Q α) (p : Q → ℚ) (w : List α) (F : Finset Q) :
    ∑ y ∈ F, A.pushMap w p y = ∑ x ∈ A.preimage F w, p x := by
  simp only [Automaton.pushMap, LinearMap.coe_mk, AddHom.coe_mk, Automaton.preimage, sum_filter]
  rw [sum_comm]
  simp

/-- A rational row cannot give the same intermediate mass on all
short preimages of a test in a synchronizing automaton. -/
lemma weighted_variation (hs : A.IsSynchronizing) (p : Q → ℚ) {v : ℚ}
    (hv : 0 < v) (hv' : v < ∑ x, p x)
    (h : ∀ u : List α, u.length ≤ Fintype.card Q →
      ∑ x ∈ A.preimage F u, p x = v) : False := by
  have he (u : List α) (hu : u.length ≤ Fintype.card Q) :
      ∑ y ∈ F, A.pushMap u p y = v := by
    rw [sum_push,h u hu]
  have hid : ∑ y ∈ F, p y = v := by simpa using he [] (Nat.zero_le _)
  have hall (z : Q → ℚ) (hz : z ∈ Submodule.span ℚ
      {z | ∃ w : List α, w.length ≤ Fintype.card Q ∧ z = A.pushMap w p - p}) :
      ∑ y ∈ F, z y = 0 := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w, hw, rfl⟩ := hz
      simp only [Pi.sub_apply,sum_sub_distrib, he w hw,hid,sub_self]
    | zero => simp
    | add z z' _ _ hz hz' => simp [sum_add_distrib,hz,hz']
    | smul a z _ hz => simp [← mul_sum,hz]
  obtain ⟨w,y,hw⟩ := hs
  have hw' := hall _ (mem_short_variations A p w)
  simp only [Pi.sub_apply,sum_sub_distrib,hid,sum_push,sub_eq_zero] at hw'
  by_cases hy : y ∈ F
  · have hf : A.preimage F w = univ := by ext; simp [hw,hy]
    rw [hf] at hw'
    exact hv'.ne hw'.symm
  have hf : A.preimage F w = ∅ := by ext; simp [hw,hy]
  rw [hf,sum_empty] at hw'
  exact hv.ne hw'

lemma variation (hs : A.IsSynchronizing)
    (hv : 0 < v) (hv' : v < score N M #X #Y)
    (h : ∀ u : List α, u.length ≤ Fintype.card Q →
      score N M #(X ∩ A.preimage F u) #(Y ∩ A.preimage F u) = v) : False := by
  let p := weight X Y N M
  apply weighted_variation (F := F) hs p (v := v) (by exact_mod_cast hv)
  · rw [show p = weight X Y N M from rfl,weight_sum,inter_univ,inter_univ]
    exact_mod_cast hv'
  intro u hu
  rw [show p = weight X Y N M from rfl,weight_sum,h u hu]

lemma pre_append (A : Automaton Q α) (F : Finset Q) (u w : List α) :
    A.preimage F (u ++ w) = A.preimage (A.preimage F w) u := by ext; simp

/-- A fixed suffix can be absorbed in the test. -/
lemma variation_suffix (hs : A.IsSynchronizing)
    (hv : 0 < v) (hv' : v < score N M #X #Y) (c : α)
    (h : ∀ u : List α, u.length ≤ Fintype.card Q →
      score N M #(X ∩ A.preimage F (block Q c u (0,0)))
        #(Y ∩ A.preimage F (block Q c u (0,0))) = v) : False := by
  apply variation (F := A.preimage F (List.replicate (Fintype.card Q) c)) hs hv hv'
  intro u hu
  simpa only [block,Nat.zero_add,Nat.add_zero,pre_append] using h u hu

end TruthMines.TwoCycleReset
