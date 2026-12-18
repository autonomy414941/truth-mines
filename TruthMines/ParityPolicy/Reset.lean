import TruthMines.ParityPolicy.ClimbCost

/-! Return to the small grid after every strict gain in rank. -/

open Polynomial TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy

noncomputable section

open Search

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Bits ι → Bit}
variable {d H b : ℕ} {a : Vec ι} {l r : Word ι}

def resetOne (b : ℕ) (l : Word ι) : List ι → Vec ι → Search ι (Vec ι)
  | [], a => .done a
  | i::is, a =>
    (pick (grid (Fintype.card ι)) fun t =>
      (measure (Function.update a i t::l)).bind fun z => .done (decide (b ≤ z))).bind
      fun t => resetOne b l is (Function.update a i (t.getD 0))

def reset (b : ℕ) : Word ι → Word ι → Search ι (Word ι)
  | [], r => .done r
  | a::l, r =>
    (resetOne b (l++r) Finset.univ.toList a).bind fun v => reset b l (v::r)

private theorem update_exists (hb : b ≤ score f (a::l)) (i : ι) :
    ∃ t ∈ grid (Fintype.card ι), b ≤ score f (Function.update a i t::l) := by
  let v := Function.update a i 0
  let e : Vec ι := Pi.single i 1
  have he (t : Poly) : Function.update a i t = v + t • e := by
    funext j
    by_cases h : j = i
    · subst j; simp [v,e]
    · simp [v,e,h]
  obtain ⟨t,ht,_,hp⟩ := grid_pivot ((matrix f (v::l)).map up)
    ((matrix f (e::l)).map up) (up (a i)) 0
  rw [← score_step,← score_step,← he,← he,Function.update_eq_self] at hp
  exact ⟨t,ht,hb.trans hp⟩

private theorem update_small (ha : ∀ i, (a i).natDegree ≤ H)
    (hH : Fintype.card ι + 1 ≤ H) (i : ι) {t : Poly}
    (ht : t ∈ grid (Fintype.card ι)) (j : ι) :
    (Function.update a i t j).natDegree ≤ H := by
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    exact (grid_height ht).trans hH
  · rw [Function.update_of_ne h]; exact ha _

private theorem reset_one_spec (is : List ι) (hH : Fintype.card ι + 1 ≤ H)
    (ha : ∀ i, (a i).natDegree ≤ H) (hl : Small H l) (hd : l.length + 1 ≤ d)
    (hb : b ≤ score f (a::l)) :
    let op := resetOne b l is a
    op.Within f d H (is.length * (Fintype.card ι + 2)) ∧
    b ≤ score f (op.eval f::l) ∧
    ∀ j, (op.eval f j).natDegree ≤ Fintype.card ι + 1 ∨ (j ∉ is ∧ op.eval f j = a j) := by
  induction is generalizing a with
  | nil => exact ⟨True.intro,hb,fun _ => Or.inr ⟨by simp,rfl⟩⟩
  | cons i is ih =>
    let p : Poly → Search ι Bool := fun t =>
      (measure (Function.update a i t::l)).bind fun z => .done (decide (b ≤ z))
    have hc : (pick (grid (Fintype.card ι)) p).Within f d H (Fintype.card ι + 2) := by
      rw [← grid_card,← Nat.mul_one (grid _).card]
      apply within_pick
      intro t ht
      unfold p
      apply Within.bind (b := 1) (c := 0)
      · exact within_measure hd (small_cons.mpr ⟨update_small ha hH i ht,hl⟩)
      · exact True.intro
    obtain ⟨t,ht,he,hr⟩ : ∃ t ∈ grid (Fintype.card ι),
        (pick (grid (Fintype.card ι)) p).eval f = some t ∧
        b ≤ score f (Function.update a i t::l) := by
      cases h : (pick (grid (Fintype.card ι)) p).eval f with
      | none =>
        obtain ⟨t,ht,hr⟩ := update_exists hb i
        have hn := pick_none h t ht
        simp only [p,eval_bind,eval_measure,eval_done] at hn
        exact False.elim (hn (decide_eq_true hr))
      | some t =>
        obtain ⟨ht,hh⟩ := pick_some h
        simp only [p,eval_bind,eval_measure,eval_done] at hh
        exact ⟨t,ht,rfl,of_decide_eq_true hh⟩
    obtain ⟨hcost,hout,hgood⟩ := ih (update_small ha hH i ht) hr
    simp only [resetOne, List.length_cons,Nat.succ_mul,eval_bind]
    rw [add_comm]
    refine ⟨hc.bind ?_,?_⟩
    · rw [he]; exact hcost
    · unfold p at he
      simp only [he, Option.getD_some]
      refine ⟨hout,fun j => ?_⟩
      rcases hgood j with hj | ⟨hj,hv⟩
      · exact Or.inl hj
      by_cases hji : j = i
      · subst j
        rw [hv,Function.update_self]
        exact Or.inl (grid_height ht)
      · exact Or.inr ⟨by simp [hj,hji],hv.trans (Function.update_of_ne hji _ _)⟩

theorem reset_spec (hH : Fintype.card ι + 1 ≤ H)
    (hl : Small H l) (hr : Small (Fintype.card ι + 1) r)
    (hd : l.length + r.length ≤ d) (hb : b ≤ score f (l ++ r)) :
    let op := reset b l r
    op.Within f d H (l.length * (Fintype.card ι * (Fintype.card ι + 2))) ∧
    (op.eval f).length = l.length + r.length ∧
    Small (Fintype.card ι + 1) (op.eval f) ∧ b ≤ score f (op.eval f) := by
  induction l generalizing r with
  | nil =>
    rw [List.nil_append] at hb
    exact ⟨True.intro,by simp [reset],hr,hb⟩
  | cons a l ih =>
    rw [small_cons] at hl
    rw [List.cons_append] at hb
    rw [List.length_cons] at hd
    obtain ⟨hc,hb',hs⟩ := reset_one_spec Finset.univ.toList hH hl.1
      (small_append.mpr ⟨hl.2,hr.mono hH⟩) (by rw [List.length_append]; omega : (l++r).length+1 ≤ d) hb
    let v := (resetOne b (l++r) Finset.univ.toList a).eval f
    have hv (j : ι) : (v j).natDegree ≤ Fintype.card ι + 1 :=
      (hs j).resolve_right (fun h => h.1 (by simp))
    have hb'' : b ≤ score f (l ++ v::r) := by
      rw [score_perm f List.perm_middle]; exact hb'
    obtain ⟨hc',hl',hs',hb₀⟩ := ih hl.2 (small_cons.mpr ⟨hv,hr⟩) (by simp; omega) hb''
    rw [Finset.length_toList,Finset.card_univ] at hc
    simp only [reset,eval_bind,List.length_cons,Nat.succ_mul]
    rw [add_comm]
    exact ⟨hc.bind hc',hl'.trans (by simp; omega),hs',hb₀⟩

end

end TruthMines.ParityPolicy
