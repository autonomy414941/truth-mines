module

public import TruthMines.Core.Automata.ReachablePairs.Bounds
public import TruthMines.Core.Automata.SubsetReset.NoTriple

/-!
# The no-triple corank estimate from the general sparse-image bound

Steer a doubled output to any point of a short image. Its fast neighbors
cannot occur in the longer image, so the rank-loss bound also controls
its internal degree. Specialize the existing sparse reachable-pair count
and retain the earlier error constant, including zero rank loss.
-/

@[expose] public section

open TruthMines.Core.Automata Finset
open TruthMines.Core.Automata.SubsetReset
open scoped Classical

namespace TruthMines.Core.Automata.ReachablePairs

variable {Q α : Type*} [DecidableEq Q] {A : Automaton Q α} {t : ℕ}
variable [Fintype Q]

/-- If the short words have small corank, few edges are available along the
trajectory of a pair that has yet to meet. -/
theorem low_corank_bound [Nonempty Q] (hsync : A.IsSynchronizing)
    (hsc : A.IsStronglyConnected) (hn : 3 ≤ Fintype.card Q)
    {T L P b h r : ℕ} (hT : NoTriple A T) (hL : 1 ≤ L)
    (ht : 2*L + Fintype.card Q + 3*P + t ≤ T)
    (hslow : A.maxCorankAtLength (2*L + Fintype.card Q + 2*P) ≤
      A.maxCorankAtLength L + r)
    (hb : 0 < b) (herr : 4*b^2*r ≤ Fintype.card Q) (hsmall : 10*r < h)
    (hsep : 4*Fintype.card Q^2 ≤ b*h^2)
    (hP : b^b * Fintype.card Q < P) :
    2*t ≤ A.maxCorankAtLength L ^ 2 +
      (12*r + 4*h + b^b*(6*r))*Fintype.card Q := by
  obtain ⟨v, hv, _, hc⟩ := A.exists_word_maxCorankAtLength hsync L
  let R := A.image univ v
  change R.card + _ = _ at hc
  obtain ⟨x, hx⟩ := exists_doubled hsync hn hL hc
  have hxR : x ∈ R := hx.mem_image
  have hRsize : 1 < R.card := by
    by_contra! h
    obtain ⟨z, hz⟩ := (A.isResetWord_iff_card_image_univ_le_one v).mpr h
    have hcap := hT v (by omega) z
    simp [hz] at hcap
    omega
  obtain ⟨y, hy, hne⟩ := exists_mem_ne hRsize x
  have hrank (w : List α) (hw : w.length ≤ 2*L + Fintype.card Q + 2*P) :
      R.card ≤ #(A.image univ w) + r := by
    have := (A.corank_le_maxCorankAtLength hw).trans hslow
    omega
  have hloss (u : List α) (hu : u.length ≤ 2*P) :
      R.card ≤ #(A.image R u) + r := by
    have h := hrank (v ++ u) (by simp only [List.length_append]; omega)
    simpa only [A.image_append] using h
  have hd (u : List α) (hu : u.length ≤ P) (z : Q) (hz : z ∈ A.image R u) :
      #(bipartiteAbove (A.AreMergedWithin (t+P)) (A.image R u) z) ≤ r := by
    obtain ⟨q, _, hqz⟩ := A.mem_image.mp (show z ∈ A.image univ (v ++ u) by
      rwa [A.image_append])
    obtain ⟨w, hw, hxw⟩ := A.exists_word_le_pred_card hsc x q
    let a := (v ++ w) ++ (v ++ u)
    have ha : a.length ≤ 2*L + Fintype.card Q + 2*P := by
      simp only [a, List.length_append]
      omega
    have hz' : Doubled A a z := by
      have h := (hx.append w).append (v ++ u)
      rwa [hxw, hqz] at h
    have hsub : bipartiteAbove (A.AreMergedWithin (t+P)) (A.image R u) z ⊆
        A.image R u \ A.image univ a := by
      intro p hp
      obtain ⟨hp', he⟩ := (mem_bipartiteAbove _).mp hp
      exact mem_sdiff.mpr ⟨hp', fun hp'' => hT.no_third hz' (by omega) hp'' he⟩
    have hsub' : A.image univ a ⊆ A.image R u := by
      have h := A.image_univ_append_subset (v ++ w) (v ++ u)
      rwa [A.image_append univ v u] at h
    apply (card_le_card hsub).trans
    rw [card_sdiff_of_subset hsub']
    have hX := A.card_image_le R u
    have := hrank a ha
    omega
  have hl := reachable_lower (t := t) hsync hxR hy hne.symm (hT.no_third hx (by omega) hy)
  have herr' : 2*b^2*r ≤ Fintype.card Q :=
    (Nat.mul_le_mul_right r (Nat.mul_le_mul_right (b^2) (by omega : 2 ≤ 4))).trans herr
  have hu := sparse_reachable_count (A := A) (R := R) (t := t) (e := r)
    (by omega) ⟨x, hxR⟩ hb herr' hsep hP hloss hd
  have hsq := square_estimate (by omega : 2 ≤ Fintype.card Q) hc (hl.trans hu)
  -- To retain the earlier error constant, the spare allowance h is at least six.
  -- No positivity of the rank-loss parameter r is needed.
  have h6 : 6 ≤ h := by
    by_cases hr : r = 0
    · have hlarge := reachable_lower (t := 3*P) hsync hxR hy hne.symm
        (hT.no_third hx (by omega) hy)
      have hcap := Rel.card_interedges_le_mul (Reachable A R (3*P)) (univ : Finset Q) univ
      simp only [card_univ, ← pow_two] at hcap
      have hlim : 6*P ≤ Fintype.card Q^2 := by omega
      have hbpow : b ≤ b^b := by
        calc
          b = b^1 := by simp
          _ ≤ b^b := Nat.pow_le_pow_right hb (by omega)
      have hbp : b * Fintype.card Q ≤ P :=
        (Nat.mul_le_mul_right _ hbpow).trans hP.le
      have hmul : (6*b) * Fintype.card Q ≤ Fintype.card Q * Fintype.card Q := by
        calc
          _ = 6*(b*Fintype.card Q) := Nat.mul_assoc _ _ _
          _ ≤ 6*P := Nat.mul_le_mul_left _ hbp
          _ ≤ _ := by simpa only [pow_two] using hlim
      have hbn : 6*b ≤ Fintype.card Q :=
        Nat.le_of_mul_le_mul_right hmul (by omega)
      by_contra! hh
      have hB : b*h^2 ≤ b*25 :=
        Nat.mul_le_mul_left b (Nat.pow_le_pow_left (by omega : h ≤ 5) 2)
      have hN : 30*b ≤ 5*Fintype.card Q := by
        calc
          _ = 5*(6*b) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hbn
      have hNN : 3*Fintype.card Q ≤ Fintype.card Q^2 := by
        rw [pow_two]
        exact Nat.mul_le_mul_right _ hn
      omega
    · omega
  have hcoeff : 3*h + 9*r + 6 + b^b*r ≤ 12*r + 4*h + b^b*(6*r) := by
    have := Nat.mul_le_mul_left (b^b) (show r ≤ 6*r by omega)
    omega
  exact hsq.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcoeff) _)

end TruthMines.Core.Automata.ReachablePairs
