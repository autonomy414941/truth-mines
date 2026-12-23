module

public import TruthMines.Core.Complexity.ArithmeticCircuit.SignedDigitAddition.Target
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# The actual first-stage transfer digit

The full interval of incoming transfers is absorbed iff the remainder
leaves sufficient room at both ends. The quotient supplies a transfer
whenever it does not exceed the largest allowed value. Clipping that
one endpoint is valid because the largest position sum is bounded.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition

/-- A local transfer realizing Parhami's first stage with the largest admissible quotient,
clipped at the last transfer digit. Only the supplied position sum
is read at run time. -/
def localTransfer (r a l u p : ℤ) : ℤ := min u ((p+a-l)/r)

theorem twoStage_endpoints {r a b l u : ℤ} {t : ℤ→ℤ} (hr : 2≤r)
    (ha : 0≤a) (hb : 0≤b) (h : TwoStage r a b l u t) :
    a≤(r-1)*l ∧ b≤(r-1)*u := by
  obtain ⟨hl,_,hu,_,h⟩ := h
  obtain ⟨ll,_,hh⟩ := h (-2*a) le_rfl (by omega)
  obtain ⟨_,ur,hh'⟩ := h (2*b) (by omega) le_rfl
  have hr0 : 0≤r := by omega
  have e₁ := mul_le_mul_of_nonneg_left ll hr0
  have e₂ := mul_le_mul_of_nonneg_left ur hr0
  have low := ((absorb_iff hl hu).mp hh).1
  have high := ((absorb_iff hl hu).mp hh').2
  rw [mul_neg] at e₁
  simpa only [sub_mul,one_mul] using
    (show a≤r*l-l ∧ b≤r*u-u by omega)

theorem twoStage_width {r a b l u : ℤ} {t : ℤ→ℤ} (hr : 2≤r)
    (_ha : 0≤a) (_hb : 0≤b) (hab : r≤a+b) (h : TwoStage r a b l u t) :
    l+u≤redundancy r a b := by
  obtain ⟨hl,hla,hu,_,h⟩ := h
  let p := r-1-a+l
  have hr0 : 0≤r := by omega
  change l+u≤a+b+1-r
  by_cases hp : p≤2*b
  · obtain ⟨_,_,hs⟩ := h p (by dsimp [p]; omega) hp
    obtain ⟨lo,hi⟩ := (absorb_iff hl hu).mp hs
    have ht : t p ≤ 0 := by
      by_contra ne
      have mul := mul_le_mul_of_nonneg_left (show 1≤t p by omega) hr0
      rw [mul_one] at mul
      dsimp [p] at lo mul
      omega
    have mul := mul_nonpos_of_nonneg_of_nonpos hr0 ht
    dsimp [p] at hi mul
    omega
  · let q := -1-a+l
    have hq : -2*a≤q := by dsimp [p] at hp; dsimp [q]; omega
    obtain ⟨_,_,hs⟩ := h q hq (by dsimp [q]; omega)
    obtain ⟨lo,hi⟩ := (absorb_iff hl hu).mp hs
    have ht : t q ≤ -1 := by
      by_contra ne
      have mul := mul_nonneg hr0 (show 0≤t q by omega)
      dsimp [q] at lo mul
      omega
    have mul := mul_le_mul_of_nonneg_left ht hr0
    rw [show (-1 : ℤ) = -(1 : ℤ) by decide,mul_neg,mul_one] at mul
    dsimp [q] at hi mul
    omega

/-- The exact published rule exists for any sufficiently wide
transfer interval that also covers the two endpoint position sums. -/
theorem localTransfer_valid {r a b l u : ℤ} (hr : 2≤r)
    (hl : 0≤l) (hla : l≤a) (hu : 0≤u) (hub : u≤b)
    (hal : a≤(r-1)*l) (hbu : b≤(r-1)*u)
    (hwide : l+u≤redundancy r a b) :
    TwoStage r a b l u (localTransfer r a l u) := by
  refine ⟨hl,hla,hu,hub,?_⟩
  intro p hp hp'
  let z := p+a-l
  let g := z/r
  have hr0 : 0<r := by omega
  have hdiv := Int.emod_add_mul_ediv z r
  have hm0 := Int.emod_nonneg z (by omega : r≠0)
  have hm1 := Int.emod_lt_of_pos z hr0
  have h₁ : r*g≤z := by dsimp [g]; omega
  have h₂ : z<r*g+r := by dsimp [g]; omega
  have hgl : -l≤g := by
    by_contra ne
    have e := mul_le_mul_of_nonneg_left (show g≤-l-1 by omega) hr0.le
    rw [mul_sub,mul_neg,mul_one] at e
    rw [sub_mul,one_mul] at hal
    dsimp [z] at h₂
    omega
  change -l≤min u g ∧ min u g≤u ∧ _
  refine ⟨le_min (by omega) hgl,min_le_left _ _,(absorb_iff hl hu).mpr ?_⟩
  unfold localTransfer
  change -a+l≤p-r*min u g ∧ p-r*min u g≤b-u
  unfold redundancy at hwide
  by_cases hgu : g≤u
  · rw [min_eq_right hgu]
    dsimp [z] at h₁ h₂
    omega
  · rw [min_eq_left (by omega : u≤g)]
    have eu := mul_le_mul_of_nonneg_left (show u≤g by omega) hr0.le
    rw [sub_mul,one_mul] at hbu
    dsimp [z] at h₁
    omega

end TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition
