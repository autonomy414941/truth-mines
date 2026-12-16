import TruthMines.BoundedCycleReset.Compression

/-!
# A power saving at any fixed number of cycles

Compress large sets using rendezvous on a designated cycle. Once
the rank falls to at most N/k, merge pairs by the ordinary quadratic
bound. The time to reach the sink component is also quadratic.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.BoundedCycleReset

variable {Q α ι : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q] {A : Automaton Q α}
    {c : α} {R k N : ℕ}

private lemma small (hs : A.IsSynchronizing) (S : Finset Q) :
    ∃ w, w.length ≤ #S * Fintype.card Q ^ 2 ∧ #(A.image S w) ≤ 1 := by
  by_cases hm : 2 ≤ #S
  · obtain ⟨u,hu,hl⟩ := TwoCycleReset.cheap_pair hs hm
    obtain ⟨v,hv,hz⟩ := small hs (A.image S u)
    refine ⟨u++v,?_,by rwa [Automaton.image_append]⟩
    rw [List.length_append]
    linarith only [hu,hv,Nat.mul_le_mul_right (Fintype.card Q^2) (Nat.succ_le_of_lt hl)]
  exact ⟨[],by simp,by simpa using Nat.le_of_lt_succ (lt_of_not_ge hm)⟩
termination_by #S

private lemma shrink [Fintype ι] [Nonempty ι] {X : ι → Finset Q}
    (H : Decomposition A c X) (hc : A.IsStronglyConnected)
    (hs : A.IsSynchronizing) (h : Scale R k N) (hn : Fintype.card Q ≤ N)
    (hr : Fintype.card ι ≤ R) (S : Finset Q) :
    ∃ w, w.length ≤ #S * price R k N + N/k*N^2 ∧ #(A.image S w) ≤ 1 := by
  by_cases hm : N/k < #S
  · obtain ⟨u,hu,hl⟩ := H.compress hc hs h hn hr S hm
    obtain ⟨v,hv,hz⟩ := shrink H hc hs h hn hr (A.image S u)
    refine ⟨u++v,?_,by rwa [Automaton.image_append]⟩
    rw [List.length_append]
    linarith only [hu,hv,Nat.mul_le_mul_right (price R k N) (Nat.succ_le_of_lt hl)]
  obtain ⟨w,hw,hz⟩ := small hs S
  exact ⟨w,hw.trans ((Nat.mul_le_mul (not_lt.mp hm) (Nat.pow_le_pow_left hn 2)).trans
    (Nat.le_add_left _ _)),hz⟩
termination_by #S

private lemma strong (H : AtMostCycles A c R) (hc : A.IsStronglyConnected)
    (hs : A.IsSynchronizing) (h : Scale R k N) (hn : Fintype.card Q ≤ N) :
    A.resetThreshold ≤ (2*R+7)*N^2*(N/k) := by
  obtain ⟨m,hm,hr,X,hX⟩ := H.decompose
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨w,hw,hz⟩ := shrink hX hc hs h hn (by simpa using hr) univ
  rw [card_univ] at hw
  refine (A.resetThreshold_le_of_card_image_le_one hz).trans (hw.trans ?_)
  have hu := Nat.mul_le_mul_right (price R k N) hn
  unfold price at *
  linarith only [hu]

lemma at_scale (H : AtMostCycles A c R) (hs : A.IsSynchronizing)
    (h : Scale R k (Fintype.card Q)) :
    A.resetThreshold * k ≤ (2*R+8) * Fintype.card Q ^ 3 := by
  let n := Fintype.card Q
  have hn : Fintype.card A.SinkState ≤ n :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  obtain ⟨x,hx⟩ := A.sinkFinset_nonempty_of_isSynchronizing hs
  let : Nonempty A.SinkState := ⟨⟨x,hx⟩⟩
  have hu := strong H.sink A.sinkAutomaton_isStronglyConnected
    (A.sinkAutomaton_isSynchronizing hs) h hn
  have hl : (n - #A.sinkFinset)^2 ≤ n^2 * (n/k) :=
    (Nat.pow_le_pow_left (Nat.sub_le _ _) _).trans (Nat.le_mul_of_pos_right _ h.time)
  have he : A.resetThreshold ≤ (2*R+8)*n^2*(n/k) := by
    refine (A.resetThreshold_le_sq_add_sinkAutomaton hs).trans ?_
    change (n - #A.sinkFinset)^2 + A.sinkAutomaton.resetThreshold ≤ _
    change _ ≤ (2*R+7)*n^2*(n/k) at hu
    linarith only [hl,hu]
  change A.resetThreshold * k ≤ (2*R+8)*n^3
  linarith only [Nat.mul_le_mul_right k he,
    Nat.mul_le_mul_left ((2*R+8)*n^2) (Nat.div_mul_le_self n k)]

/-- A lower cutoff for the integer root in the choice of parameters. -/
def cutoff (R : ℕ) := 8+R^2+exponent R*logPower R

private lemma root (hr : 0 < R) (hn : cutoff R ^ exponent R ≤ N) :
    ∃ k, Scale R k N := by
  let s := (range (N+1)).filter (fun k => k ^ exponent R ≤ N)
  have hc : cutoff R ∈ s := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_iff.mpr ((Nat.le_self_pow (exponent_pos R).ne' _).trans hn)),hn⟩
  obtain ⟨k,hk,hmax⟩ := s.exists_max_image id ⟨_,hc⟩
  have hm : cutoff R ≤ k := hmax _ hc
  unfold cutoff at hm
  refine ⟨k,hr,by omega,by omega,by omega,(mem_filter.mp hk).2,?_⟩
  by_contra! h
  have he : k+1 ∈ s := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_iff.mpr ((Nat.le_self_pow (exponent_pos R).ne' _).trans h)),h⟩
  exact Nat.not_succ_le_self _ (hmax _ he)

/-- For each fixed R the reset threshold is O_R(n^(3−1/exponent R))
whenever a letter has at most R cycles. No connectivity hypothesis is
needed, and other letters and cycle lengths are unrestricted. -/
theorem bounded_cycles_subcubic (A : Automaton Q α) (c : α) (R : ℕ)
    (hr : 0 < R) (H : AtMostCycles A c R) (hs : A.IsSynchronizing) :
    A.resetThreshold ^ exponent R * Fintype.card Q ≤
      ((cutoff R + 2*(2*R+8)) * Fintype.card Q^3) ^ exponent R := by
  let n := Fintype.card Q
  by_cases h : cutoff R ^ exponent R ≤ n
  · obtain ⟨k,hk⟩ := root hr h
    have hu := at_scale H hs hk
    have hp := hk.pos
    have he : A.resetThreshold * (k+1) ≤ (cutoff R+2*(2*R+8))*n^3 := by
      change A.resetThreshold * k ≤ (2*R+8)*n^3 at hu
      linarith only [hu,Nat.mul_le_mul_left A.resetThreshold (show k+1 ≤ 2*k by omega),
        Nat.zero_le (cutoff R*n^3)]
    apply le_trans (Nat.mul_le_mul_left _ hk.hi.le)
    rw [← mul_pow]
    exact Nat.pow_le_pow_left he _
  obtain ⟨w,hw,hz⟩ := small hs univ
  rw [card_univ] at hw
  have ht : A.resetThreshold ≤ n^3 := by
    refine (A.resetThreshold_le_of_card_image_le_one hz).trans (hw.trans ?_)
    change n * n^2 ≤ n^3
    exact le_of_eq (by ring)
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left ht (exponent R)) (le_of_not_ge h)).trans ?_
  rw [← mul_pow,mul_comm (n^3)]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _

end TruthMines.BoundedCycleReset
