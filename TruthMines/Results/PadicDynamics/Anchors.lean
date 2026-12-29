module

public import TruthMines.Results.PadicDynamics.TileSearch

/-!
# A common starting point for incompatible prefix decompositions

The coded iterates may be prefixes without their underlying words
being nested. Use a tile and a bin of width n which occur together for
arbitrarily long prefixes. Starting at the earliest occurrence of that
tile in the bin leaves a short return to the start in any of these
decompositions.
-/

@[expose] public section
noncomputable section

namespace TruthMines.PadicDynamics

open MahlerPeriods Core.Combinatorics.Words Filter

variable {A : Type} [Fintype A] {W : A → ℕ → List ℤ} {d : ℕ → ℤ}
  [Sampling] {D M : ℕ}

def ReturnsTo (d : ℕ → ℤ) (n i j : ℕ) :=
  i ≤ j ∧ j < i+n ∧ block d (2*n) i = block d (2*n) j

private def bin (d : ℕ → ℤ) (W : A → ℕ → List ℤ) (h t : ℕ) (a : A) (n : ℕ) : Set ℕ :=
  {k | h*n ≤ k ∧ t*n ≤ k ∧ k < (t+1)*n ∧ Spells d k (W a n) ∧ 2*n ≤ (W a n).length}

omit [Fintype A] in
private theorem choose_bin (T : Tiles d W D M) (hD : 2 ≤ D) (h L : ℕ) :
    ∃ b : A × Fin (h+M+2), ∃ (l : List A) (k e : ℕ → ℕ), Segment d W k e l ∧
      ∀ᶠ n in along, (h+M+2+L)*n ≤ e n ∧ k n ∈ bin d W h b.2.val b.1 n := by
  obtain ⟨c,a,l,j,k,e,hk,hl⟩ :=
    T.nearby (i := fun n => h*n) (H := h) (.of_forall fun _ => le_rfl) (h+M+2+L)
  have he : ∀ᶠ n in along, ∃ t : Fin (h+M+2), (h+M+2+L)*n ≤ e n ∧
      k n ∈ bin d W h t.val a n := by
    filter_upwards [hl,hk.head,T.bound,(eventually_gt_atTop 0).filter_mono along_le]
      with n hn hs hb hn'
    rcases hn with ⟨he,hD',-,hj,hi,hk',hk''⟩
    have hu := hb c
    have ht : k n < (h+M+2)*n := by
      rw [add_mul,add_mul]; omega
    exact ⟨⟨k n / n,(Nat.div_lt_iff_lt_mul hn').mpr ht⟩,he,hi.le.trans hk',
      Nat.div_mul_le_self ..,(Nat.div_lt_iff_lt_mul hn').mp (Nat.lt_succ_self _),
      hs,(Nat.mul_le_mul_right _ hD).trans hD'⟩
  obtain ⟨t,ht⟩ := Ultrafilter.eventually_exists_iff.mp he
  exact ⟨(a,t),_,k,e,hk,ht⟩

omit [Fintype A] [Sampling] in
private theorem from_first {h t n k : ℕ} {a : A} (hk : k ∈ bin d W h t a n) :
    let j := sInf (bin d W h t a n)
    h*n ≤ j ∧ j < (t+1)*n ∧ ReturnsTo d n j k := by
  let j := sInf (bin d W h t a n)
  have hj : j ∈ bin d W h t a n := Nat.sInf_mem ⟨k,hk⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hj
  refine ⟨h₁,h₃,Nat.sInf_le hk,?_,?_⟩
  · have := hk.2.2.1
    rw [Nat.succ_mul] at this
    exact this.trans_le (Nat.add_le_add_right h₂ _)
  · simpa only [add_zero] using h₄.agree hk.2.2.2.1
      (t := 0) (m := 2*n) (by rwa [zero_add])

theorem Tiles.anchor (T : Tiles d W D M) (hD : 2 ≤ D) (h : ℕ) :
    ∃ τ : ℕ → ℕ, (∀ᶠ n in along, h*n ≤ τ n ∧ τ n ≤ (h+M+2)*n) ∧
      ∀ L : ℕ, ∃ (l : List A) (k e : ℕ → ℕ), Segment d W k e l ∧
        ∀ᶠ n in along, ReturnsTo d n (τ n) (k n) ∧ τ n + L*n ≤ e n := by
  have hf := (Eventually.of_forall (f := atTop) (choose_bin T hD h)).frequently
  obtain ⟨⟨a,t⟩,hL⟩ := frequently_exists.mp hf
  let τ (n : ℕ) := sInf (bin d W h t.val a n)
  have hb (n : ℕ) : (t.val+1)*n ≤ (h+M+2)*n := Nat.mul_le_mul_right _ t.isLt
  refine ⟨τ,?_,fun L => ?_⟩
  · obtain ⟨L,-,l,k,e,-,hk⟩ := frequently_atTop.mp hL 0
    filter_upwards [hk] with n hn
    have hj := from_first hn.2
    exact ⟨hj.1,hj.2.1.le.trans (hb n)⟩
  · obtain ⟨L',hL',l,k,e,hs,hk⟩ := frequently_atTop.mp hL L
    refine ⟨l,k,e,hs,?_⟩
    filter_upwards [hk] with n hn
    have hj := from_first hn.2
    refine ⟨hj.2.2,?_⟩
    apply le_trans _ hn.1
    rw [add_mul]
    exact Nat.add_le_add (hj.2.1.le.trans (hb n)) (Nat.mul_le_mul_right _ hL')

end TruthMines.PadicDynamics
