module

public import TruthMines.Results.StrictStability.Alignment
public import TruthMines.Results.StrictStability.Routing

/-! Simultaneous extraction of intervals for a controller with finitely
many wires. Cutting the packet path can reduce any one score by at most
a fixed amount. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

variable {E I U : Type} [Finite E] [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
variable (D : Device E I) (A : ClockMatrix U)

omit [Fintype I] [DecidableEq I] in
theorem extract_packet (L : ℝ) (i : I) (k N : ℕ) :
    ∃ M, ∀ w : List (Packet D), M ≤ w.length → L ≤ energy A.s (tape D w i) →
      ∃ v, v <:+: w ∧ N ≤ v.length ∧ Legal k (tape D v i) := by
  obtain ⟨K,hK,hs⟩ := speed_bound D i
  obtain ⟨M,hM⟩ := A.fine.extract k (N*K+K) L
  refine ⟨M,fun w hw he => ?_⟩
  obtain ⟨u,hu,hlen,hl⟩ := hM _ (hw.trans (tape_length D w i)) he
  obtain ⟨v,hv,hv',ht⟩ := align_tape D hK hs hu N hlen
  exact ⟨v,hv,hv',hl.interval ht⟩

omit [Fintype I] in
theorem many_extract (L : ℝ) (k N : ℕ) (J : Finset I) :
    ∃ M, ∀ w : List (Packet D), M ≤ w.length → (∀ i, L ≤ energy A.s (tape D w i)) →
      ∃ v, v <:+: w ∧ N ≤ v.length ∧ ∀ i ∈ J, Legal k (tape D v i) := by
  induction J using Finset.induction_on generalizing N with
  | empty => exact ⟨N,fun w hw _ => ⟨w,⟨[],[],by simp⟩,hw,by simp⟩⟩
  | @insert i J _ ih =>
    obtain ⟨K,hK⟩ := extract_packet D A (L-4*(budget A.C A.B*A.s)) i k N
    obtain ⟨M,hM⟩ := ih K
    refine ⟨M,fun w hw he => ?_⟩
    obtain ⟨u,hu,hlen,hl⟩ := hM w hw he
    have hg := A.fine.infix_bound (tape_infix D hu i)
    obtain ⟨v,hv,hv',ht⟩ := hK u hlen (by linarith [he i])
    refine ⟨v,hv.trans hu,hv',?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ht
    exact (hl j hj).interval (tape_infix D hv j)

/-- Finite approximations with the same precision on every wire. -/
def Approximates (M : ℕ) :=
  ∀ k N : ℕ, ∃ (r : ℕ) (d : Bool) (w : List (Packet D)),
    N ≤ w.length ∧ Walk D M r d w ∧ ∀ i, Legal k (tape D w i)

theorem approximates_of_not_decay {M : ℕ} (hm : 0 < M) (h : ¬ Decays (switches D A M)) :
    Approximates D M := by
  unfold Decays at h
  push Not at h
  obtain ⟨ε,hε,h⟩ := h
  intro k N
  obtain ⟨R,hR⟩ := many_extract D A (floorScore I A ε) k N Finset.univ
  obtain ⟨w,hw,i,j,he⟩ := h (R+1)
  have hn : wordProd (switches D A M) w i j ≠ 0 := by
    intro hz
    rw [hz,Rat.cast_zero,abs_zero] at he
    linarith
  obtain ⟨hp,hq⟩ := walk_of_entry D A M hm w i j hn
  rw [hq] at he
  have hh := payload_high D A w (List.length_pos_iff.mp (by omega)) i.2 j.2 hε he
  obtain ⟨v,hv,hv',ht⟩ := hR w (by omega) hh
  obtain ⟨r,d,hr⟩ := walk_infix D hp hv
  exact ⟨r,d,v,hv',hr,fun i => ht i (Finset.mem_univ _)⟩

end TruthMines.Results.StrictStability
