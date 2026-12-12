module

public import TruthMines.VanDerWaerdenGroupedCharacters.Segments
public import TruthMines.VanDerWaerdenJacobi.PairedWindows

/-!
# Local checks for large binary characters

One test per block of starting positions. For dilation by `g`, pull back
the segment starting at `g * start` modulo `p` at stride `g`. For coverage,
read the two blocks beginning at `start` to include all overhangs.
-/

@[expose] public section

namespace TruthMines.VanDerWaerdenGroupedCharacters

open VanDerWaerdenSeventeen
open VanDerWaerdenJacobi (seen bit_seen)

def test (p g k n : Nat) (xs : List Nat) (j : Nat) : Bool :=
  let b := 2^n
  let a := j*b
  let mask := low (min b (p-a))
  allBelow (fun c =>
    let source := word b xs c
    let dest := word b xs ((c+1)%2)
    let target := segment b p dest ((g*a)%p) g
    let pulled := gatherStride target (g-1) n ((g-1).log2+1)
    let input := extract b source a 1
    ((pulled &&& mask) == (input &&& mask)) &&
    ((seen k (segment b p source a 2) &&& mask) == mask)) 2

variable {p g k n count a c i : Nat} {xs : List Nat}

private theorem local_test (hg : 0 < g) (hk : 0 < k) (kb : k ≤ 2^n)
    (hp : 2*2^n ≤ p) (gp : g*2^n ≤ p) (hc : p ≤ count*2^n)
    (ok : allBelow (test p g k n xs) count = true)
    (ha : a < p) (lt : c < 2) :
    ((row (2^n) p count xs c).testBit a →
        (row (2^n) p count xs ((c+1)%2)).testBit ((g*a)%p)) ∧
      ∃ i < k, (row (2^n) p count xs c).testBit ((a+i)%p) := by
  let b := 2^n
  have hb : 0 < b := Nat.two_pow_pos _
  let j := a/b
  let i := a%b
  let s := j*b
  have hi : i < b := Nat.mod_lt a hb
  have e : s+i = a := by
    dsimp [s, j, i]
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hs : s < p := by omega
  have ih : i < min (2^n) (p-j*2^n) := show i < min b (p-s) by omega
  have hj : j < count := (Nat.div_lt_iff_lt_mul hb).mpr (Nat.lt_of_lt_of_le ha hc)
  have line := allBelow_spec ok hj
  unfold test at line
  have tests := allBelow_spec line lt
  simp only [Bool.and_eq_true, beq_iff_eq] at tests
  constructor
  · intro bit
    have chk := congrArg (fun x : Nat => x.testBit i) tests.1
    simp only [Nat.testBit_and, bit_low, decide_eq_true ih, Bool.and_true] at chk
    rw [bit_gatherStride _ _ _ _ _ hi Nat.lt_log2_self, Nat.sub_add_cancel hg,
      bit_segment hb (Nat.mod_lt _ (by omega : 0 < p)) (Nat.mul_lt_mul_of_pos_left hi hg) gp,
      Nat.mod_add_mod, ← Nat.mul_add, e, bit_extract hb (by simpa only [Nat.one_mul] using hi :
        i < 1*b), e] at chk
    rw [bit_row hb hc ha] at bit
    rw [bit_row hb hc (Nat.mod_lt _ (by omega : 0 < p)), chk, bit]
  · have chk := congrArg (fun x : Nat => x.testBit i) tests.2
    simp only [Nat.testBit_and, bit_low, decide_eq_true ih, Bool.and_true] at chk
    obtain ⟨t, ht, hit⟩ := bit_seen hk chk
    rw [bit_segment hb hs (by omega : i+t < 2*b) hp, ← Nat.add_assoc, e] at hit
    exact ⟨t, ht, by rwa [bit_row hb hc (Nat.mod_lt _ (by omega : 0 < p))]⟩

theorem windows_of_tests (hg : 0 < g) (hk : 0 < k) (kb : k ≤ 2^n)
    (hp : 2*2^n ≤ p) (gp : g*2^n ≤ p) (hc : p ≤ count*2^n)
    (ok : allBelow (test p g k n xs) count = true) :
    Windows p 2 1 (row (2^n) p count xs) k g := by
  have hb := Nat.two_pow_pos n
  refine ⟨fun _ _ => unused hb hc (by omega), unique hb hc,
    fun _ lt _ ha => (local_test hg hk kb hp gp hc ok ha lt).1, ?_⟩
  intro c lt t ht x hx
  rw [show t = 0 by omega]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt lt]
  exact (local_test hg hk kb hp gp hc ok hx lt).2

end TruthMines.VanDerWaerdenGroupedCharacters
