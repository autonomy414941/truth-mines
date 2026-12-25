module

public import TruthMines.Results.ShortLaw.Bough

/-!
# The periodic walk is deterministic
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

variable {P n i j x k q z l t : ℕ} {I J : Span} {w : Tape} {A : Finset Span} {a : Sym}

namespace Wheels
variable (D : Wheels w n P A)

theorem phase_valid (hw : Reduced w n) (h : I ∈ A) (hi : i ∈ I.pts) (hk : k ∈ I.pts)
    (hs : Step w n i a j) (ht : Step w n k a l)
    (hb : ph I (D.q I) i ≠ 0) (hc : ph I (D.q I) i ≠ I.len%D.q I)
    (he : ph I (D.q I) i = ph I (D.q I) k) : D.v j = D.v l := by
  obtain ⟨hl,hr⟩ := D.interior h hi hb hc
  obtain ⟨hl',hr'⟩ := D.interior h hk (by rw [← he]; exact hb) (by rw [← he]; exact hc)
  have f := (D.good h).2.2.1
  have hn := (D.good h).1
  rcases hs.describe with ⟨_,h1,rfl⟩|⟨_,h1,rfl⟩ <;>
    rcases ht.describe with ⟨_,h2,rfl⟩|⟨_,h2,rfl⟩
  · exact D.same h (by simp; omega) (by simp; omega) ((D.step_mod h hl.le hl'.le).mp he)
  · have hh := phase_label (D.fits h) f hl.le hr hl'.le hr' he
    exact (hw l (by omega) (hh.symm.trans (h1.symm.trans h2))).elim
  · have hh := phase_label (D.fits h) f hl.le hr hl'.le hr' he
    exact (hw j (by omega) (hh.trans (h2.symm.trans h1))).elim
  · exact D.same h (by simp; omega) (by simp; omega)
      ((D.step_mod h (by omega : I.lo ≤ j) (by omega : I.lo ≤ l)).mpr he)

theorem mid (he : D.v i = .mid I z) :
    I ∈ A ∧ i ∈ I.pts ∧ ph I (D.q I) i = z ∧ z ≠ 0 ∧ z ≠ I.len%D.q I := by
  by_cases ha : i ∈ bulk A
  · obtain ⟨J,g,hj⟩ := mem_biUnion.mp ha
    rw [D.agree g hj] at he
    unfold tag paint root at he
    dsimp only at he
    split at he
    · contradiction
    split at he
    · contradiction
    split at he
    · contradiction
    split at he
    · contradiction
    obtain ⟨rfl,rfl⟩ := Pin.mid.inj he
    exact ⟨g,hj,rfl,by omega,by omega⟩
  rw [D.clean ha,root] at he; contradiction

include D in
private theorem differ (hw : Reduced w n) (h : I ∈ A) (g : J ∈ A)
    (hl : x = I.lo) (hr : x = J.hi) (he : t+1 = P) :
    west w P x t ≠ east w P x t := by
  have hh := (D.fits h).long
  have hn := (D.good h).1
  have hc := (D.fits g).long
  unfold west east
  rw [show x+P-1-t=x by omega,show x-P+t=x-1 by omega]
  have hg := hw (x-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hg
  exact fun h => hg (by rw [← h,bar_bar])

theorem valid (hw : Reduced w n) : Valid w n D.v := by
  intro i a j k l hs ht hv
  cases he : D.v i with
  | mid I z =>
    obtain ⟨h,hi,rfl,h1,h2⟩ := D.mid he
    exact D.phase_valid hw h hi (D.mid (hv.symm.trans he)).2.1 hs ht h1 h2
      (D.mid (hv.symm.trans he)).2.2.1.symm
  | tree x s =>
    have hu := hv.symm.trans he
    cases s with
    | nil => exact D.valid_root hw hs ht he hu
    | cons b s =>
      by_cases hg : s.length+1 < P
      · exact (D.turn_eq hw hs he hg).trans (D.turn_eq hw ht hu hg).symm
      obtain ⟨I,h,hi,hb,h'⟩ := D.twig he
      obtain ⟨J,g,hk,_,g'⟩ := D.twig hu
      have hh := (D.good h).2.1
      have hn := (D.good g).2.1
      have hl := (D.fits h).left
      have hr := (D.fits h).right
      rcases h' with ⟨h1,h2,h3,_⟩|⟨h1,h2,h3,_⟩ <;>
        rcases g' with ⟨g1,g2,g3,_⟩|⟨g1,g2,g3,_⟩
      · have := (D.good h).overlap (D.good g) (by omega) (by omega)
        subst J
        exact D.phase_valid hw h hi hk hs ht (by omega) (by omega) (by omega)
      · exact (D.differ hw h g h1 g1 (by omega : s.length+1=P) (h3.symm.trans g3)).elim
      · exact (D.differ hw g h g1 h1 (by omega : s.length+1=P) (g3.symm.trans h3)).elim
      · have := (D.good h).overlap (D.good g) (by omega) (by omega)
        subst J
        exact D.phase_valid hw h hi hk hs ht (by omega) (by omega) (by omega)
end Wheels

end TruthMines.Results.ShortLaw
