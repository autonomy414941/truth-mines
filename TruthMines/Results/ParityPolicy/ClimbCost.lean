module

public import TruthMines.Results.ParityPolicy.Climb

/-! The search takes at most (n+2)² tests per unprocessed anchor. -/

@[expose] public section

open Polynomial TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy

noncomputable section

open Search

variable {ι : Type} {L H d b : ℕ} {a u : Vec ι} {l r us : Word ι}

theorem Small.mono (h : Small L l) (hL : L ≤ H) : Small H l :=
  fun x hx i => (h x hx i).trans hL

variable [Fintype ι] [DecidableEq ι] {f : Bits ι → Bit}

omit [DecidableEq ι] in
private theorem small_move (ha : ∀ i, (a i).natDegree ≤ L)
    (hu : ∀ i, (u i).natDegree ≤ L) {t : Poly} (ht : t.natDegree ≤ Fintype.card ι + 1)
    (i : ι) : ((a + t • u) i).natDegree ≤ L + (Fintype.card ι + 1) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply natDegree_add_le_of_degree_le
  · exact (ha i).trans (Nat.le_add_right _ _)
  · exact natDegree_mul_le.trans ((Nat.add_le_add ht (hu i)).trans_eq (add_comm _ _))

private theorem small_jump (ha : ∀ i, (a i).natDegree ≤ L) {t : Poly}
    (ht : t ∈ grid (Fintype.card ι)) (j i : ι) :
    ((a + t • (Pi.single j 1 : Vec ι)) i).natDegree ≤ L + (Fintype.card ι + 1) :=
  small_move (u := (Pi.single j 1 : Vec ι)) ha (fun i => by rw [Pi.single_apply]; split <;> simp) (grid_height ht) i

private theorem jump_cost (ha : ∀ i, (a i).natDegree ≤ L)
    (ht : l.length + 1 ≤ d) (hs : Small (L + (Fintype.card ι + 1)) l) :
    (jump b a l).Within f d (L + (Fintype.card ι + 1))
      (Fintype.card ι * (Fintype.card ι + 2)) := by
  unfold jump
  have hc : (Finset.univ (α := ι) ×ˢ grid (Fintype.card ι)).card * 1 =
      Fintype.card ι * (Fintype.card ι + 2) := by simp [grid_card]
  rw [← hc]
  apply within_pick
  rintro ⟨i,t⟩ h
  apply Within.bind (b := 1) (c := 0)
  · exact within_measure ht (small_cons.mpr ⟨small_jump ha (Finset.mem_product.mp h).2 i,hs⟩)
  · exact True.intro

private theorem slide_cost (ha : ∀ i, (a i).natDegree ≤ L) (hu : ∀ i, (u i).natDegree ≤ L)
    (ht : l.length + 1 ≤ d) (hs : Small (L + (Fintype.card ι + 1)) l)
    (htr : us.length + 1 ≤ d) (hsr : Small (L + (Fintype.card ι + 1)) us) :
    (slide b a u l us).Within f d (L + (Fintype.card ι + 1))
      ((Fintype.card ι + 2) * 2) := by
  unfold slide
  rw [← grid_card]
  apply within_pick
  intro t h
  have he := small_move ha hu (grid_height h)
  apply Within.bind (b := 1) (c := 1)
  · exact within_measure ht (small_cons.mpr ⟨he,hs⟩)
  apply Within.bind (b := 1) (c := 0)
  · exact within_signal htr (small_cons.mpr ⟨he,hsr⟩)
  · exact True.intro

/-- Height and query count along every actual execution, including the
fallback branches if given an invalid witness. -/
theorem climb_cost (hl : Small L l) (hr : Small (L + (Fintype.card ι + 1)) r)
    (hu : Small L us) (hd : l.length + r.length ≤ d) (he : us.length + r.length ≤ d) :
    (climb b l r us).Within f d (L + (Fintype.card ι + 1))
        (l.length * (Fintype.card ι + 2)^2) ∧
      Small (L + (Fintype.card ι + 1)) ((climb b l r us).eval f) := by
  induction l generalizing r us with
  | nil => exact ⟨True.intro,hr⟩
  | cons a l ih =>
    cases us with
    | nil => exact ⟨True.intro, small_append.mpr ⟨hl.mono (Nat.le_add_right _ _),hr⟩⟩
    | cons u us =>
      rw [small_cons] at hl hu
      rw [List.length_cons] at hd he
      have htl : (l++r).length+1 ≤ d := by rw [List.length_append]; omega
      have htu : (us++r).length+1 ≤ d := by rw [List.length_append]; omega
      have hsl := small_append.mpr ⟨hl.2.mono (Nat.le_add_right _ _),hr⟩
      have hsu := small_append.mpr ⟨hu.2.mono (Nat.le_add_right _ _),hr⟩
      have hcost : (a::l).length * (Fintype.card ι + 2)^2 =
          Fintype.card ι * (Fintype.card ι + 2) +
          ((Fintype.card ι + 2) * 2 + l.length * (Fintype.card ι + 2)^2) := by
        rw [List.length_cons]; ring
      rw [climb,hcost,eval_bind]
      have h₁ := jump_cost (b := b) (f := f) hl.1 htl hsl
      refine And.imp (fun h => h₁.bind h) id ?_
      cases h : (jump b a (l++r)).eval f with
      | some x =>
        obtain ⟨i,t⟩ := x
        exact ⟨True.intro,small_cons.mpr
          ⟨small_jump hl.1 (Finset.mem_product.mp (pick_some h).1).2 i,hsl⟩⟩
      | none =>
        have h₂ := slide_cost (b := b) (f := f) hl.1 hu.1 htl hsl htu hsu
        let p := (slide b a u (l++r) (us++r)).eval f
        have ht : (p.getD 0).natDegree ≤ Fintype.card ι + 1 := by
          cases hp : p with
          | none => simp
          | some t =>
            unfold p at hp
            exact grid_height (pick_some hp).1
        have hv := small_move hl.1 hu.1 ht
        have hrec := ih hl.2 (small_cons.mpr ⟨hv,hr⟩) hu.2
          (by simp; omega) (by simp; omega)
        exact ⟨h₂.bind hrec.1,by simpa only [eval_bind] using hrec.2⟩

end

end TruthMines.ParityPolicy
