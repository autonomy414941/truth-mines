import TruthMines.OrbitReset.DenseTransfer

open Finset TruthMines.CernyCubicResetBound TruthMines.TransitiveReset

namespace TruthMines.OrbitReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

def CaptureMove (A : Automaton Q α) (I J : Finset Q) (L : ℕ) :=
  ∀ x ∈ I, ∃ w : List α, w.length ≤ L ∧ A.eval x w ∈ J ∧
    (∀ z ∈ I ∪ J, A.eval z w ∈ I ∪ J) ∧ (∀ z ∈ J, A.eval z w ∈ J)

def Captured (A : Automaton Q α) (I J : Finset Q) (w : List α) :=
  I.filter (fun x => A.eval x w ∈ J)

omit [Fintype Q] in
/-- Capture is counted in original labels, so merging inside the receiving
set cannot undo a previous step. -/
lemma capture_rounds {I J : Finset Q} {L : ℕ}
    (h : CaptureMove A I J L) (t : ℕ) :
    ∃ w : List α, w.length ≤ t*L ∧ (∀ x ∈ I, A.eval x w ∈ I ∪ J) ∧
      min t #I ≤ #(Captured A I J w) := by
  induction t with
  | zero => exact ⟨[], by simp,fun x hx => by simp [hx],by simp⟩
  | succ t ih =>
    obtain ⟨w,hw,hclosed,hcount⟩ := ih
    by_cases hfull : Captured A I J w = I
    · exact ⟨w,hw.trans (Nat.mul_le_mul_right _ (by omega)),hclosed,by simp [hfull]⟩
    have hsub : Captured A I J w ⊆ I := filter_subset _ _
    have hss : Captured A I J w ⊂ I := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hfull⟩
    obtain ⟨x,hx,hxc⟩ := exists_of_ssubset hss
    have hxJ : A.eval x w ∉ J := by
      simpa [Captured,hx] using hxc
    have hxI := (mem_union.mp (hclosed x hx)).resolve_right hxJ
    obtain ⟨u,hu,hux,huc,huj⟩ := h (A.eval x w) hxI
    have hn : ∀ z ∈ I, A.eval z (w++u) ∈ I∪J := by
      intro z hz
      simpa using huc _ (hclosed z hz)
    have hinc : insert x (Captured A I J w) ⊆ Captured A I J (w++u) := by
      intro z hz
      rw [mem_insert] at hz
      rcases hz with rfl|hz
      · simp [Captured,hx,hux]
      · have he := mem_filter.mp hz
        exact mem_filter.mpr ⟨he.1,by simpa using huj _ he.2⟩
    have hg := card_le_card hinc
    rw [card_insert_of_notMem hxc] at hg
    refine ⟨w++u,?_,hn,?_⟩
    · rw [List.length_append,Nat.succ_mul]
      omega
    · have hb := card_lt_card hss
      omega


lemma count_destinations {r : ℕ} {o : Q → Fin r} {i j : Fin r} {w : List α} {T C : ℕ}
    (h : OnOrbitFiber A o i T C) (hw : w.length ≤ T) :
    #(Captured A (shade o i) (shade o j) w) ≤
      C*#(A.image (shade o i) w ∩ shade o j) := by
  let I := shade o i
  let V := A.image I w ∩ shade o j
  let Y := Captured A I (shade o j) w
  have hh : Y ⊆ V.biUnion (fun y => A.preimage {y} w ∩ I) := by
    intro x hx
    obtain ⟨hxI,hxJ⟩ := mem_filter.mp hx
    apply mem_biUnion.mpr
    exact ⟨A.eval x w,mem_inter.mpr ⟨A.mem_image.mpr ⟨x,hxI,rfl⟩,hxJ⟩,
      mem_inter.mpr ⟨by simp,hxI⟩⟩
  refine (card_le_card hh).trans (card_biUnion_le.trans ((sum_le_sum (fun y _ => h w y hw)).trans ?_))
  simp [Nat.mul_comm,V,I]

lemma capture_transfer {r : ℕ} {o : Q → Fin r} {i j : Fin r} {L T C t : ℕ}
    (h : CaptureMove A (shade o i) (shade o j) L)
    (hI : OnOrbitFiber A o i T C) (ht : t*L ≤ T) :
    ∃ w : List α, w.length ≤ t*L ∧
      min t #(shade o i) ≤ C*#(A.image (shade o i) w ∩ shade o j) := by
  obtain ⟨w,hw,_,hc⟩ := capture_rounds h t
  exact ⟨w,hw,hc.trans (count_destinations hI (hw.trans ht))⟩


/-- A leaking gate can be repaired on the current image. No restriction
is made on its action on unoccupied points of the receiving set. -/
def AdaptiveCapture (A : Automaton Q α) (I J : Finset Q) (L g : ℕ) :=
  ∀ U ⊆ I ∪ J, #(U ∩ J) < g → ∀ x ∈ U ∩ I,
    ∃ w : List α, w.length ≤ L ∧ A.eval x w ∈ J ∧
      (∀ z ∈ U, A.eval z w ∈ I ∪ J) ∧ (∀ z ∈ U ∩ J, A.eval z w ∈ J)

omit [Fintype Q] in
lemma adaptive_rounds {I J : Finset Q} {L g : ℕ}
    (h : AdaptiveCapture A I J L g) (t : ℕ) :
    ∃ w : List α, w.length ≤ t*L ∧ (∀ x ∈ I, A.eval x w ∈ I ∪ J) ∧
      (g ≤ #(A.image I w ∩ J) ∨ min t #I ≤ #(Captured A I J w)) := by
  induction t with
  | zero => exact ⟨[], by simp,fun x hx => by simp [hx],Or.inr (by simp)⟩
  | succ t ih =>
    obtain ⟨w,hw,hclosed,hcount⟩ := ih
    have hw' := hw.trans (Nat.mul_le_mul_right _ (Nat.le_succ t))
    by_cases hdone : g ≤ #(A.image I w ∩ J)
    · exact ⟨w,hw',hclosed,Or.inl hdone⟩
    have hcount := hcount.resolve_left hdone
    by_cases hfull : Captured A I J w = I
    · exact ⟨w,hw',hclosed,Or.inr (by simp [hfull])⟩
    have hsub : Captured A I J w ⊆ I := filter_subset _ _
    have hss : Captured A I J w ⊂ I := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hfull⟩
    obtain ⟨x,hx,hxc⟩ := exists_of_ssubset hss
    have hxJ : A.eval x w ∉ J := by simpa [Captured,hx] using hxc
    have hxI := (mem_union.mp (hclosed x hx)).resolve_right hxJ
    have lim : A.image I w ⊆ I∪J := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := A.mem_image.mp hz
      exact hclosed y hy
    have hsrc : A.eval x w ∈ A.image I w ∩ I :=
      mem_inter.mpr ⟨A.mem_image.mpr ⟨x,hx,rfl⟩,hxI⟩
    obtain ⟨u,hu,hux,huc,huj⟩ := h _ lim (by omega) _ hsrc
    have hn : ∀ x ∈ I, A.eval x (w++u) ∈ I∪J := by
      intro x hx
      simpa using huc _ (A.mem_image.mpr ⟨x,hx,rfl⟩)
    have hinc : insert x (Captured A I J w) ⊆ Captured A I J (w++u) := by
      intro z hz
      rw [mem_insert] at hz
      rcases hz with rfl|hz
      · simp [Captured,hx,hux]
      · have he := mem_filter.mp hz
        have hj := huj _ (mem_inter.mpr ⟨A.mem_image.mpr ⟨z,he.1,rfl⟩,he.2⟩)
        exact mem_filter.mpr ⟨he.1,by simpa using hj⟩
    have hg := card_le_card hinc
    rw [card_insert_of_notMem hxc] at hg
    refine ⟨w++u,?_,hn,Or.inr ?_⟩
    · rw [List.length_append,Nat.succ_mul]
      omega
    · have hb := card_lt_card hss
      omega

lemma adaptive_transfer {r : ℕ} {o : Q → Fin r} {i j : Fin r} {L T C t g : ℕ}
    (h : AdaptiveCapture A (shade o i) (shade o j) L g)
    (hI : OnOrbitFiber A o i T C) (ht : t*L ≤ T)
    (hC : C*g ≤ min t #(shade o i)) (hC' : 0 < C) :
    ∃ w : List α, w.length ≤ t*L ∧ g ≤ #(A.image (shade o i) w ∩ shade o j) := by
  obtain ⟨w,hw,_,hc⟩ := adaptive_rounds h t
  refine ⟨w,hw,hc.elim id ?_⟩
  intro hcount
  have hh := hC.trans (hcount.trans (count_destinations hI (hw.trans ht)))
  exact Nat.le_of_mul_le_mul_left hh hC'

omit [Fintype Q] in
/-- Independent steering on the sending and receiving sets repairs one
leaking destination of the gate by moving a currently empty site there. -/
lemma adaptive_of_one_leak {I J : Finset Q} {L₁ L₂ : ℕ} {p z : Q} {a : α}
    (ha : A.step p a ∈ J)
    (hc : ∀ x ∈ I ∪ J, A.step x a ∈ I ∪ J)
    (hj : ∀ x ∈ J, x ≠ z → A.step x a ∈ J)
    (moveI : ∀ x ∈ I, ∃ w : List α, w.length ≤ L₁ ∧ A.eval x w = p ∧
      (∀ y ∈ I, A.eval y w ∈ I) ∧ (∀ y ∈ J, A.eval y w = y))
    (moveJ : ∀ x ∈ J, ∃ w : List α, w.length ≤ L₂ ∧ A.eval x w = z ∧
      Function.Injective (fun y => A.eval y w) ∧
      (∀ y ∈ J, A.eval y w ∈ J) ∧ (∀ y ∈ I, A.eval y w = y)) :
    AdaptiveCapture A I J (L₁+L₂+1) #J := by
  intro U hU hcard x hx
  have hss : U ∩ J ⊂ J := Finset.ssubset_iff_subset_ne.mpr
    ⟨inter_subset_right, by intro he; rw [he] at hcard; omega⟩
  obtain ⟨y,hy,hyU⟩ := exists_of_ssubset hss
  obtain ⟨v,hv,hvz,hvinj,hvJ,hvI⟩ := moveJ _ hy
  obtain ⟨w,hw,hwp,hwI,hwJ⟩ := moveI _ (mem_inter.mp hx).2
  refine ⟨v++w++[a],?_,?_,?_,?_⟩
  · simp only [List.length_append,List.length_singleton]
    omega
  · simpa [hvI x (mem_inter.mp hx).2,hwp] using ha
  · intro s hs
    simp only [Automaton.eval_append,Automaton.eval_singleton]
    apply hc
    rcases mem_union.mp (hU hs) with hi | hj'
    · exact mem_union_left _ (by simpa [hvI s hi] using hwI s hi)
    · have hv' := hvJ s hj'
      exact mem_union_right _ (by simpa [hwJ _ hv'] using hv')
  · intro s hs
    have hv' := hvJ s (mem_inter.mp hs).2
    have hh : A.eval s v ≠ z := by
      intro he
      have he' := hvinj (he.trans hvz.symm)
      exact hyU (he' ▸ hs)
    simpa [hwJ _ hv'] using hj _ hv' hh


lemma adaptive_fiber_transfer {r : ℕ} {o : Q → Fin r} {i j : Fin r}
    {L T C t g d q : ℕ} (ho : Classifies (forward A) o)
    (hC : 0 < C) (hd : 0 < d) (hq : 0 < q)
    (h : AdaptiveCapture A (shade o i) (shade o j) L g)
    (hI : OnOrbitFiber A o i (T+Fintype.card Q^2/q+t*L) C)
    (ht : C*g ≤ min t #(shade o i)) (hg : #(shade o j) ≤ d*g)
    (hn : transferCut d q C ≤ Fintype.card Q) :
    OnOrbitFiber A o j T (transferCount d C-1) := by
  obtain ⟨a,ha,hcover⟩ := adaptive_transfer h hI (show t*L ≤ (T+Fintype.card Q^2/q)+t*L from Nat.le_add_left _ _) ht hC
  apply orbit_fiber_transfer (a := a) (h := Fintype.card Q^2/q)
    (hK := (by unfold transferCount; positivity : 0 < transferCount d C))
    (fun w y hw => hI w y (by omega))
  intro X hX hcard
  have hden := hg.trans (Nat.mul_le_mul_left d hcover)
  obtain ⟨v,hv,hh⟩ := dense_placement ho d q C hd hq inter_subset_right hX hden hcard hn
  have hl := (Nat.le_div_iff_mul_le hq).mpr (by simpa [mul_comm] using hv :
    v.length*q ≤ Fintype.card Q^2)
  exact ⟨v,hl,hh.trans_le (card_le_card (inter_subset_inter (Subset.rfl) inter_subset_left))⟩

end TruthMines.OrbitReset
