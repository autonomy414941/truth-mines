module

public import TruthMines.Results.PadicDynamics.TileSearch

/-!
# Comparing positions in long substitution images

Move forward by at most n to a multiple of n within the current
image, keeping room for Bn symbols. Near the end of the image use
the start of the next long image instead. In that case the greater
distance moved is compensated by a longer common block.
-/

@[expose] public section
noncomputable section

namespace TruthMines.PadicDynamics

open MahlerPeriods Core.Combinatorics.Words Filter

variable {A : Type} {W : A → ℕ → List ℤ} {d : ℕ → ℤ}
  {i : ℕ → ℕ} {B M : ℕ}

def spanFactor (B t : ℕ) := if t = 0 then B+2 else 1

theorem span_bounds (B t : ℕ) : 1 ≤ spanFactor B t ∧ spanFactor B t ≤ B+2 := by
  unfold spanFactor
  split <;> omega

/-- A position at offset tn from a tile start and with enough symbols
remaining for the comparison at that offset. -/
def Aligned (d : ℕ → ℤ) (W : A → ℕ → List ℤ) (B : ℕ) (a : A) (t n k : ℕ) :=
  ∃ j, k = j+t*n ∧ Spells d j (W a n) ∧ t*n + B*(spanFactor B t*n) ≤ (W a n).length

theorem Aligned.agree {a : A} {t n k k' : ℕ} (h : Aligned d W B a t n k)
    (h' : Aligned d W B a t n k') :
    block d (B*(spanFactor B t*n)) k = block d (B*(spanFactor B t*n)) k' := by
  obtain ⟨j,rfl,hj,hl⟩ := h
  obtain ⟨j',rfl,hj',-⟩ := h'
  exact hj.agree hj' hl

private theorem grid {j k n m : ℕ} (hn : 0 < n) (hj : j ≤ k) (hm : k < j+m)
    (hu : m ≤ M*n) : ∃ t : Fin (M+2), t.val ≠ 0 ∧ k ≤ j+t.val*n ∧ j+t.val*n ≤ k+n := by
  let a := (k-j)/n
  have ha : a < M := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
  have hlo : a*n ≤ k-j := Nat.div_mul_le_self _ _
  have hhi : k-j < (a+1)*n := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
  rw [Nat.succ_mul] at hhi
  exact ⟨⟨a+1,by omega⟩,Nat.succ_ne_zero _,by dsimp; rw [Nat.succ_mul];omega,
    by dsimp;rw [Nat.succ_mul];omega⟩

theorem Tiles.align [Sampling] (T : Tiles d W (B*(B+2)) M) {H : ℕ}
    (hi : ∀ᶠ n in along, i n ≤ H*n) :
    ∃ (a : A) (t : Fin (M+2)), ∀ᶠ n in along, ∃ k : ℕ, i n ≤ k ∧
      k ≤ i n + spanFactor B t.val * n ∧ Aligned d W B a t.val n k := by
  obtain ⟨b,a,l,j,k,e,hk,h⟩ := T.nearby hi 0
  by_cases hc : ∀ᶠ n in along, i n + (B+1)*n ≤ j n + (W b n).length
  · refine ⟨b,Ultrafilter.eventually_exists_iff.mp ?_⟩
    filter_upwards [h,hc,T.bound,(eventually_gt_atTop 0).filter_mono along_le]
      with n h hn hu hn'
    obtain ⟨t,ht,ht',ht''⟩ := grid hn' h.2.2.2.1 h.2.2.2.2.1 (hu b)
    have hw : spanFactor B t.val = 1 := ite_eq_right ht
    refine ⟨t,_,ht',by rwa [hw,one_mul],j n,rfl,h.2.2.1,?_⟩
    rw [hw,one_mul]
    rw [Nat.succ_mul] at hn
    omega
  · refine ⟨a,0,?_⟩
    filter_upwards [h,Ultrafilter.eventually_not.mpr hc,hk.head] with n hn hc' h'
    rcases hn with ⟨-,hl,-,-,hi',hj,hk'⟩
    refine ⟨k n,hi'.le.trans hj,?_,k n,by simp,h',?_⟩
    · simp only [Fin.val_zero,spanFactor,↓reduceIte,Nat.succ_mul]
      rw [Nat.succ_mul] at hc'
      omega
    · simpa only [Fin.val_zero,spanFactor,↓reduceIte,zero_mul,zero_add,mul_assoc] using hl

end TruthMines.PadicDynamics
