module

public import TruthMines.Results.StrictStability.Packets

/-! Rounding the endpoints of a long wire interval inward to complete
packets discards at most two packets' worth of letters. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

theorem shorter_prefix {α : Type} {a b c d : List α} (h : a++b=c++d)
    (hl : a.length ≤ c.length) : a <+: c := by
  have he := congrArg (List.take a.length) h
  rw [List.take_left,List.take_append_of_le_length hl] at he
  exact List.prefix_iff_eq_take.mpr he

variable {E I : Type} (D : Device E I)

theorem speed_bound [Finite E] (i : I) : ∃ K : ℕ, 0 < K ∧ ∀ e, D.speed e i ≤ K := by
  obtain ⟨K,hK⟩ := (Set.finite_range (fun e => D.speed e i)).bddAbove
  exact ⟨K+1,by omega,fun e => (hK (Set.mem_range_self e)).trans (Nat.le_succ _)⟩

theorem tape_cap {K : ℕ} {i : I} (hc : ∀ e, D.speed e i ≤ K) (w : List (Packet D)) :
    (tape D w i).length ≤ w.length*K := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [tape_cons,List.length_append,portion_length,List.length_cons,Nat.succ_mul]
    have := hc p.1
    omega

theorem round_start {K : ℕ} {i : I} (hc : ∀ e, D.speed e i ≤ K)
    (w : List (Packet D)) (n : ℕ) (hn : n ≤ (tape D w i).length) :
    ∃ p v : List (Packet D), w = p++v ∧ n ≤ (tape D p i).length ∧
      (tape D p i).length ≤ n+K := by
  induction w generalizing n with
  | nil => exact ⟨[],[],rfl,hn,Nat.zero_le _⟩
  | cons p w ih =>
    by_cases h : n ≤ D.speed p.1 i
    · exact ⟨[p],w,rfl,by simpa using h,by simp; have := hc p.1; omega⟩
    rw [tape_cons,List.length_append,portion_length] at hn
    obtain ⟨u,v,rfl,hl,hr⟩ := ih (n-D.speed p.1 i) (by omega)
    exact ⟨p::u,v,rfl,by simp; omega,by simp; omega⟩

theorem align_tape {K : ℕ} {i : I} (hk : 0 < K) (hc : ∀ e, D.speed e i ≤ K)
    {w : List (Packet D)} {u : Word} (hu : u <:+: tape D w i)
    (N : ℕ) (hn : N*K + K ≤ u.length) :
    ∃ v : List (Packet D), v <:+: w ∧ N ≤ v.length ∧ tape D v i <:+: u := by
  obtain ⟨p,t,he⟩ := hu
  obtain ⟨q,r,rfl,hq,hl⟩ := round_start D hc w p.length (by rw [←he]; simp)
  rw [List.append_assoc,tape_append] at he
  obtain ⟨a,ha⟩ := shorter_prefix he hq
  rw [←ha,List.append_assoc] at he
  have eq := List.append_cancel_left he
  rw [←ha,List.length_append] at hl
  have hh := congrArg List.length eq
  rw [List.length_append,List.length_append] at hh
  have hr : N ≤ r.length := by
    have := tape_cap D hc r
    exact le_of_mul_le_mul_right (by omega : N*K ≤ r.length*K) hk
  let v := r.take N
  have hv : v.length = N := by simp [v,hr]
  have hi : v <+: r := List.take_prefix _ _
  obtain ⟨b,hb⟩ := hi
  rw [←hb,tape_append,←List.append_assoc] at eq
  have hc' := tape_cap D hc v
  rw [hv] at hc'
  obtain ⟨z,hz⟩ := shorter_prefix eq.symm (by rw [List.length_append]; omega)
  exact ⟨v,⟨q,b,by rw [List.append_assoc,hb]⟩,hv.ge,⟨a,z,hz⟩⟩

end TruthMines.Results.StrictStability
