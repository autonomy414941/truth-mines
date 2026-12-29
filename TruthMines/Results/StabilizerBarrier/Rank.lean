module

public import TruthMines.Results.StabilizerBarrier.Failure
public import TruthMines.Results.StabilizerBarrier.Transport

/-!
# Divisibility obstruction for a simultaneous sign subspace
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {l m : ℕ}

namespace Frame

variable (F : Frame Ω l)

def negative (v : Vec Ω) (T : Finset (Label l)) (a : Label l) : Submodule ℂ (Vec Ω) :=
  F.fixed v T ⊓ LinearMap.ker (F.signed v a + 1)

theorem mem_negative (v : Vec Ω) (T : Finset (Label l)) (a : Label l) (x : Vec Ω) :
    x ∈ F.negative v T a ↔ x ∈ F.fixed v T ∧ F.signed v a x = -x := by
  simp only [negative,Submodule.mem_inf,LinearMap.mem_ker, LinearMap.add_apply,
    Module.End.one_apply, add_eq_zero_iff_eq_neg]

theorem inserted (v : Vec Ω) (T : Finset (Label l)) (a : Label l) (x : Vec Ω) :
    x ∈ F.fixed v (insert a T) ↔ x ∈ F.fixed v T ∧ F.signed v a x = x := by
  simp [and_comm]

theorem rank_sum (v : Vec Ω) (T : Finset (Label l)) (a : Label l)
    (hc : ∀ b ∈ T, Commute (F.W b) (F.W a)) :
    Module.finrank ℂ (F.fixed v T) =
      Module.finrank ℂ (F.fixed v (insert a T)) + Module.finrank ℂ (F.negative v T a) := by
  let A := F.fixed v (insert a T)
  let B := F.negative v T a
  have hd : Disjoint A B := by
    rw [Submodule.disjoint_def]
    intro x hx hy
    have h := ((F.inserted ..).mp hx).2
    have h' := ((F.mem_negative ..).mp hy).2
    ext i
    have e : -x i = x i := congrArg (fun v : Vec Ω => v i) (h'.symm.trans h)
    exact neg_eq_self.mp e
  have he : A ⊔ B = F.fixed v T := by
    apply le_antisymm
    · exact sup_le (fun x hx => ((F.inserted ..).mp hx).1)
        (fun x hx => ((F.mem_negative ..).mp hx).1)
    intro x hx
    have h : F.failTest v a x ∈ F.fixed v T := by
      intro b hb
      rw [F.fail_comm v (hc b hb),hx b hb]
    exact Submodule.mem_sup.mpr ⟨x - F.failTest v a x,(F.inserted ..).mpr
      ⟨(F.fixed v T).sub_mem hx h, F.pass_fix ..⟩,F.failTest v a x,
      (F.mem_negative ..).mpr ⟨h,F.fail_flip ..⟩,sub_add_cancel ..⟩
  have eq := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [he,hd.eq_bot,finrank_bot,add_zero] at eq
  exact eq

theorem matched_rank {v x : Vec Ω} {T : Finset (Label l)} {a : Label l}
    (hv : v ∈ F.fixed v (insert a T)) (hn : v ≠ 0)
    (hx : x ∈ F.negative v T a) (hx' : x ≠ 0) :
    Module.finrank ℂ (F.fixed v (insert a T)) = Module.finrank ℂ (F.negative v T a) := by
  obtain ⟨b,hb⟩ := F.link hx' hn
  obtain ⟨ht,ha⟩ := (F.mem_negative ..).mp hx
  obtain ⟨ht',ha'⟩ := (F.inserted ..).mp hv
  have he := (F.transport hb ha').2 ha
  have hg (u : Vec Ω) (h : u ∈ F.fixed v T) : F.W b u ∈ F.fixed v T := by
    intro p hp
    rw [(F.transport hb (ht' p hp)).1 (ht p hp), h p hp]
  apply le_antisymm
  · apply F.rank_le (b := b)
    intro u hu
    obtain ⟨h,h'⟩ := (F.inserted ..).mp hu
    exact (F.mem_negative ..).mpr ⟨hg u h,by rw [he,h']⟩
  · apply F.rank_le (b := b)
    intro u hu
    obtain ⟨h,h'⟩ := (F.mem_negative ..).mp hu
    exact (F.inserted ..).mpr ⟨hg u h,by rw [he,h',map_neg,neg_neg]⟩

theorem not_triple {n : ℕ} (hcard : Fintype.card Ω = 2^n) (T : Finset (Label l))
    (hc : F.Compatible T) (v : Vec Ω) (hn : v ≠ 0) (hv : v ∈ F.fixed v T) :
    ¬ 3 ∣ Module.finrank ℂ (F.fixed v T) := by
  induction T using Finset.induction_on with
  | empty =>
    have he : F.fixed v ∅ = ⊤ := by ext; simp
    rw [he,finrank_top,finrank_euclideanSpace,hcard]
    intro h
    have : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) h
    exact (by decide : ¬ 3 ∣ 2) this
  | @insert a T _ ih =>
    have hsub : T ⊆ insert a T := subset_insert ..
    intro hd
    apply ih (fun p hp q hq => hc p (hsub hp) q (hsub hq)) ((F.inserted ..).mp hv).1
    rw [F.rank_sum v T a (fun b hb => hc b (hsub hb) _ (mem_insert_self ..))]
    refine dvd_add hd ?_
    by_cases h : ∃ x ∈ F.negative v T a, x ≠ 0
    · obtain ⟨x,hx,hx'⟩ := h
      rw [← F.matched_rank hv hn hx hx']
      exact hd
    · push Not at h
      have he : F.negative v T a = ⊥ := by
        exact bot_unique fun x hx => (Submodule.mem_bot ..).mpr (h x hx)
      rw [he,finrank_bot]
      exact dvd_zero _

end Frame

end TruthMines.Results.StabilizerBarrier
