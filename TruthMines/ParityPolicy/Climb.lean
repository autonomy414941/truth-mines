import TruthMines.ParityPolicy.Motion

/-!
One pass through the anchors, starting with a word in their kernel.
The output has strictly higher rank. On a failed coordinate scan there
is just one recursive call, with one fewer unprocessed anchor.
-/

open Matrix Polynomial TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy

noncomputable section

open Search

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def jump (b : ℕ) (a : Vec ι) (tail : Word ι) : Search ι (Option (ι × Poly)) :=
  pick (Finset.univ ×ˢ grid (Fintype.card ι)) fun (i,t) =>
    (measure ((a + t • Pi.single i 1)::tail)).bind fun v => .done (decide (b < v))

def slide (b : ℕ) (a u : Vec ι) (tail rest : Word ι) : Search ι (Option Poly) :=
  pick (grid (Fintype.card ι)) fun t =>
    let v := a + t • u
    (measure (v::tail)).bind fun r =>
      (signal (v::rest)).bind fun z => .done (decide (b ≤ r ∧ z ≠ 0))

/-- The first list consists of unprocessed anchors and the second of
processed anchors. The last supplies the kernel directions in sequence. -/
def climb (b : ℕ) : Word ι → Word ι → Word ι → Search ι (Word ι)
  | [], r, _ => .done r
  | a::l, r, [] => .done (a::(l++r))
  | a::l, r, u::us =>
    (jump b a (l++r)).bind fun o =>
      match o with
      | some (i,t) => .done ((a + t • Pi.single i 1)::(l++r))
      | none =>
        (slide b a u (l++r) (us++r)).bind fun p =>
          climb b l ((a + p.getD 0 • u)::r) us

variable {f : Bits ι → Bit} {b : ℕ} {a u : Vec ι} {l r us : Word ι}

private theorem no_jump (h : (jump b a l).eval f = none)
    (hb : b ≤ score f (a::l)) {w : Vec ι}
    (hu : matrix f (a::l) *ᵥ u = 0) (hw : matrix f (a::l) *ᵥ w = 0) :
    matrix f (u::l) *ᵥ w = 0 := by
  apply grid_change _ hu hw
  intro i t ht
  have hn := pick_none h (i,t) (Finset.mem_product.mpr ⟨Finset.mem_univ _,ht⟩)
  simp only [eval_bind,eval_measure,eval_done] at hn
  exact (le_of_not_gt fun hlt => hn (decide_eq_true hlt)).trans hb

private theorem slide_success (hb : b ≤ score f (a::l))
    (ha : active f (u::us)) :
    ∃ t ∈ grid (Fintype.card ι), (slide b a u l us).eval f = some t ∧
      b ≤ score f ((a + t • u)::l) ∧ active f ((a + t • u)::us) := by
  cases h : (slide b a u l us).eval f with
  | none =>
    obtain ⟨t,ht,hr,hz⟩ := grid_move ha a l
    have hc := pick_none h t ht
    simp only [eval_bind,eval_measure,eval_done] at hc
    exact False.elim (hc (decide_eq_true ⟨hb.trans hr,(eval_signal _).mpr hz⟩))
  | some t =>
    obtain ⟨ht,hc⟩ := pick_some h
    simp only [eval_bind,eval_measure,eval_done] at hc
    have htest := of_decide_eq_true hc
    exact ⟨t,ht,rfl,htest.1,(eval_signal _).mp htest.2⟩

theorem climb_rank (hb : b ≤ score f (l ++ r))
    (hlen : us.length = l.length + 2)
    (hk : ∀ w ∈ us, matrix f (l ++ r) *ᵥ w = 0)
    (ha : active f (us ++ r)) :
    let out := (climb b l r us).eval f
    out.length = l.length + r.length ∧ b < score f out := by
  induction l generalizing r us with
  | nil =>
    match us with
    | [] | [_] | _::_::_::_ => simp at hlen
    | [v,w] =>
      have hw := hk w (by simp)
      rw [List.nil_append] at hw
      apply False.elim
      apply ha
      rw [List.cons_append,List.cons_append,List.nil_append,← gram_pair]
      exact (congrArg (fun z => v ⬝ᵥ z) hw).trans (dotProduct_zero _)
  | cons a l ih =>
    cases us with
    | nil => simp at hlen
    | cons u us =>
      rw [List.cons_append] at hb hk ha
      simp only [climb,eval_bind]
      cases he : (jump b a (l++r)).eval f with
      | some x =>
        obtain ⟨i,t⟩ := x
        have hc := (pick_some he).2
        simp only [eval_bind,eval_measure,eval_done] at hc
        exact ⟨by simp [Nat.succ_add],of_decide_eq_true hc⟩
      | none =>
        obtain ⟨t,_,ht,hr,hz⟩ := slide_success hb ha
        let v := a + t • u
        have hr' : b ≤ score f (l ++ v::r) := by
          rw [score_perm f List.perm_middle]; exact hr
        have ha' : active f (us ++ v::r) := (active_perm f List.perm_middle).mpr hz
        have hk' (w : Vec ι) (hw : w ∈ us) : matrix f (l ++ v::r) *ᵥ w = 0 := by
          have hw' := hk w (List.mem_cons_of_mem u hw)
          rw [matrix_perm f List.perm_middle,matrix_step,Matrix.add_mulVec,
            Matrix.smul_mulVec,hw',no_jump he hb (hk u List.mem_cons_self) hw',smul_zero,zero_add]
        have hrec := ih hr' (by simp at hlen; omega) hk' ha'
        simp only [eval_bind,ht,Option.getD_some]
        exact ⟨hrec.1.trans (by simp; omega),hrec.2⟩

end

end TruthMines.ParityPolicy
