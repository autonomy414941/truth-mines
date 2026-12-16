import TruthMines.FourRendezvous.Markers

/-!
# Obtaining short omissions from an unavoidable cell

Suppose a set has between one and three preimages under every word
in a long interval. Some short word gives at most two preimages by
linear span stabilization. Unless a triple is already available, we
can avoid one of these two points. The resulting unique surviving
point forces every fast neighbor to be missing, even after steering
the point to any prescribed state.
-/

open Finset TruthMines.CernyCubicResetBound
open TruthMines.TripleRendezvous TruthMines.TripleRendezvous.Pricing

namespace TruthMines.FourRendezvous.Cover

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {T H B h : ℕ} {u : Q → List α} {F : Finset Q}

def Mandatory (A : Automaton Q α) (H : ℕ) (F : Finset Q) :=
  ∀ w : List α, w.length ≤ H → (A.preimage F w).Nonempty ∧ (A.preimage F w).card ≤ 3

lemma Mandatory.nonempty (hm : Mandatory A H F) : F.Nonempty := by
  simpa using (hm [] (Nat.zero_le _)).1

private lemma sum_pull (A : Automaton Q α) (p : Q → ℚ) (w : List α) (F : Finset Q) :
    ∑ y ∈ F, A.pushMap w p y = ∑ z ∈ A.preimage F w, p z := by
  simp only [Automaton.pushMap, LinearMap.coe_mk, AddHom.coe_mk, Automaton.preimage, sum_filter]
  rw [sum_comm]
  simp

private lemma small_test (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (hn : 4 ≤ Fintype.card Q) (hm : Mandatory A H F) (hH : Fintype.card Q ≤ H) :
    ∃ w : List α, w.length ≤ Fintype.card Q ∧ (A.preimage F w).card ≤ 2 := by
  classical
  by_contra! h
  let p (_ : Q) : ℚ := 1
  have short (w : List α) (hw : w.length ≤ Fintype.card Q) :
      ∑ y ∈ F, A.pushMap w p y = 3 := by
    have hh := (hm w (hw.trans hH)).2
    have hh' := h w hw
    have he : (A.preimage F w).card = 3 := by omega
    simp [sum_pull,p,he]
  have base : ∑ y ∈ F, p y = 3 := by simpa using short [] (Nat.zero_le _)
  have hall (z : Q → ℚ) (hz : z ∈ Submodule.span ℚ
      {z | ∃ w : List α, w.length ≤ Fintype.card Q ∧ z = A.pushMap w p - p}) :
      ∑ y ∈ F, z y = 0 := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w, hw, rfl⟩ := hz
      simp only [Pi.sub_apply, sum_sub_distrib, short w hw, base, sub_self]
    | zero => simp
    | add z z' _ _ hz hz' => simp [sum_add_distrib, hz, hz']
    | smul a z _ hz => simp [← mul_sum, hz]
  obtain ⟨x,hx⟩ := hm.nonempty
  obtain ⟨u,y,hu⟩ := hs
  obtain ⟨v,hv⟩ := hc y x
  have he := hall _ (mem_short_variations A p (u ++ v))
  have hu' : A.preimage F (u ++ v) = univ := by ext; simp [hu,hv,hx]
  simp only [Pi.sub_apply,sum_sub_distrib,base,sum_pull,sub_eq_zero,hu',p,
    sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  have : Fintype.card Q = 3 := by exact_mod_cast he
  omega

private lemma single_survivor (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (hn : 4 ≤ Fintype.card Q) (hm : Mandatory A H F) (hH : 3*Fintype.card Q ≤ H)
    (ht : NoTriple A (2*Fintype.card Q)) :
    ∃ (r w : List α) (y : Q), r.length ≤ Fintype.card Q ∧ w.length ≤ 2*Fintype.card Q ∧
      ∀ p : Q, A.eval (A.eval p w) r ∈ F → A.eval p w = y := by
  obtain ⟨r,hr,he⟩ := small_test hs hc hn hm (by omega)
  have hp := card_pos.mpr (hm r (by omega)).1
  rcases (show (A.preimage F r).card = 1 ∨ (A.preimage F r).card = 2 by omega) with h1|h2
  · obtain ⟨y,hy⟩ := card_eq_one.mp h1
    refine ⟨r,[],y,hr,Nat.zero_le _,fun p hh => ?_⟩
    exact mem_singleton.mp (hy ▸ A.mem_preimage.mpr hh)
  obtain ⟨x,y,hxy,heq⟩ := card_eq_two.mp h2
  obtain ⟨w,hw,hw'⟩ := avoid_cell hs hc (by omega) ht (B := 0)
    (by omega) (time_singleton A x).le
  refine ⟨r,w,y,hr,hw,fun p h' => ?_⟩
  have hem : A.eval p w ∈ A.preimage F r := A.mem_preimage.mpr h'
  rw [heq,mem_insert,mem_singleton] at hem
  exact hem.resolve_left (fun h => notMem_empty p (hw' ▸
    A.mem_preimage.mpr (mem_singleton.mpr h)))

private lemma steer_survivor (hc : A.IsStronglyConnected) (hm : Mandatory A H F)
    (hH : h+3*Fintype.card Q ≤ H) (hu : Omits A h (B+4*Fintype.card Q) u)
    {r w : List α} {y : Q} (hr : r.length ≤ Fintype.card Q) (hw : w.length ≤ 2*Fintype.card Q)
    (hy : ∀ p : Q, A.eval (A.eval p w) r ∈ F → A.eval p w = y) (x : Q) :
    ∃ s : List α, s.length ≤ 4*Fintype.card Q ∧ ∀ z ∈ A.mergeNeighbors B x, z ∉ A.image univ s := by
  obtain ⟨t,ht,he⟩ := A.exists_word_le_pred_card hc y x
  refine ⟨w++t,by rw [List.length_append]; omega,?_⟩
  intro z hz hmem
  obtain ⟨hne,a,ha,ha'⟩ := A.mem_mergeNeighbors.mp hz
  obtain ⟨p,_,hp⟩ := A.mem_image.mp hmem
  obtain ⟨q,hq⟩ := (hm (u p ++ w ++ r) (by
    simp only [List.length_append]; have := (hu p).1; omega)).1
  have hq' := A.mem_preimage.mp hq
  rw [A.eval_append,A.eval_append] at hq'
  have hex : A.eval (A.eval q (u p)) (w++t) = x := by rw [A.eval_append,hy _ hq',he]
  refine (hu p).2 (A.eval q (u p)) (A.mem_mergeNeighbors.mpr
    ⟨?_,w++t++a,by simp only [List.length_append]; omega,?_⟩) (A.mem_image.mpr ⟨q,mem_univ _,rfl⟩)
  · intro e
    rw [← e,hp] at hex
    exact hne hex.symm
  · rw [A.eval_append,A.eval_append (A.eval q (u p)),hp,hex,ha']

lemma short_omissions (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (hn : 4 ≤ Fintype.card Q) (hm : Mandatory A H F) (hf : NoFour A T)
    (ht : B+4*Fintype.card Q ≤ T)
    (hH : h+3*Fintype.card Q ≤ H) (hu : Omits A h (B+4*Fintype.card Q) u) :
    ∃ v, Omits A (4*Fintype.card Q) B v := by
  by_cases he : NoTriple A (2*Fintype.card Q)
  · obtain ⟨r,w,y,hr,hw,hy⟩ := single_survivor hs hc hn hm (by omega) he
    choose v hv he' using steer_survivor hc hm hH hu hr hw hy
    exact ⟨v,fun x => ⟨hv x,he' x⟩⟩
  unfold NoTriple at he
  push Not at he
  obtain ⟨w,hw,z,hz⟩ := he
  choose v hv hv' using tripled_at hc hz
  exact ⟨v,fun x => ⟨by have := hv x; omega,
    tripled_omits hf (by have := hv x; omega) (hv' x)⟩⟩

end TruthMines.FourRendezvous.Cover
