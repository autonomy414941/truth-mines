module

public import TruthMines.Results.OrbitReset.Profiles
public import TruthMines.Results.OrbitReset.Quantization
public import TruthMines.Results.SubcubicSynchronization.Transitive

/-!
# Excluding quadratic cost per loss on dense sets

Choose the test size using the profile gap first. This fixes the
accuracy, then the fraction of quadratic time available for short
permutations, then the state count needed for placement.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords TruthMines.Core.Automata.PermutationWords.Placement
open TruthMines.Results.SubcubicSynchronization

namespace TruthMines.Results.OrbitReset

def factor (r b : ℕ) := 2*(precision r b+1)

def divisor (r D k : ℕ) := (2*r+3)*(D^2+4)*variationBound k

def threshold (r b k : ℕ) :=
  let D := factor r b
  let q := divisor r D k
  50*k + q + cut b (D*height k) q

private lemma time {k n r D : ℕ} (hk : 0 < k) (hn : divisor r D k ≤ n) :
    0 < divisor r D k ∧
    4*variationBound k*(n + r*(n+1) + n^2/divisor r D k + 1) ≤ n^2 ∧
    D^2*variationBound k*(n + r*(n+1) + n^2/divisor r D k + 1) ≤ n^2 := by
  let q := divisor r D k
  have hp : 0 < q := by unfold q divisor variationBound; positivity
  have hh : q*(n + r*(n+1) + n^2/q + 1) ≤ (2*r+3)*n^2 := by
    have hu := Nat.div_mul_le_self (n^2) q
    have hl : q*n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hn
    have he : q ≤ n^2 := (Nat.le_mul_of_pos_right _ (hp.trans_le hn)).trans hl
    linarith only [hu,hl,he,Nat.mul_le_mul_left r hl,Nat.mul_le_mul_left r he]
  refine ⟨hp,?_⟩
  generalize n + r*(n+1) + n^2/q + 1 = t at hh
  have hl : (D^2+4)*variationBound k*t ≤ n^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*r+3)
    unfold q divisor at hh
    linarith only [hh]
  constructor <;> apply le_trans _ hl <;> gcongr <;> omega

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q] {A : Automaton Q α}
    {r b d k B : ℕ} {S : Finset Q}

private lemma slow_tests (hc : A.IsStronglyConnected) (ho : FewOrbits A r)
    (hk : 0 < k) (hb : 0 < b) (hn : threshold r b k ≤ Fintype.card Q)
    (hs : Fintype.card Q ≤ k*#S) (H : Slow A k S) :
    ∃ (F : Finset Q) (o : Q → Fin r) (g : Fin r → ℚ) (t : ℚ),
      #F ≤ 10*k ∧ Classifies (forward A) o ∧ 0 < t ∧ (∀ i, 0 ≤ g i) ∧
        Tests A F o g t (Fintype.card Q + r*(Fintype.card Q+1)) b := by
  let D := factor r b
  let q := divisor r D k
  let n := Fintype.card Q
  have hn' : 0 < n := Fintype.card_pos
  change 50*k + q + cut b (D*height k) q ≤ n at hn
  obtain ⟨hq,hl,ht⟩ := time (n := n) (r := r) (D := D) hk (by change q ≤ n; omega)
  obtain ⟨p,w,J,T,_⟩ := H.balanced hk (by unfold n at *; omega) hs hl
  have he : J.Nonempty := by
    have hh := T.many
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,mul_zero] at hh
    exact hn'.not_ge hh
  obtain ⟨j,hj⟩ := he
  let F := A.preimage {j} w
  let z := A.pushMap w p j
  have hD : 0 < D := by unfold D factor; positivity
  have hD' : (0:ℝ) < D := by positivity
  have ha : Nearly A F (fun x => D*p x) (D*z) (n+r*(n+1)+n^2/q) := by
    intro v hv
    have hw := accuracy hn' hv ht (T.variation _ hj v hv)
    rw [push_preimage] at hw
    rw [← mul_sum]
    exact hw
  have hz : (precision r b:ℝ) ≤ D*z := by
    have hh := mul_lt_mul_of_pos_left (T.load j hj).1 hD'
    change D*(1/2:ℝ) < D*z at hh
    unfold D factor at hh ⊢
    push_cast at hh ⊢
    linarith only [hh]
  have hp (x) : 0 ≤ D*p x := mul_nonneg hD'.le (T.nonneg x)
  have hF : F.Nonempty := by
    by_contra hf
    have hh := (T.load j hj).1
    have hu : z = ∑ x ∈ F, p x := push_preimage A p [] w j |>.trans (by rw [Automaton.preimage_nil])
    rw [not_nonempty_iff_eq_empty.mp hf,sum_empty] at hu
    change 1/2 < z at hh
    linarith only [hu,hh]
  have hv : (D:ℝ)*z+1 ≤ (↑(D*height k:ℕ):ℝ) := by
    have hh : z+1 ≤ (height k:ℝ) := by
      unfold height z
      push_cast
      linarith only [(T.load j hj).2]
    rw [Nat.cast_mul]
    have h1 : (1:ℝ) ≤ D := by exact_mod_cast hD
    linarith only [mul_le_mul_of_nonneg_left hh hD'.le,h1]
  obtain ⟨o,ho⟩ := ho
  have hu (x) := (ha.bound hc ((Nat.le_add_right ..).trans (Nat.le_add_right ..)) hp hF x).trans hv
  obtain ⟨g,t,hg⟩ := ha.exact ho hq hb (Nat.mul_pos hD (by unfold height; omega))
    (by change cut b (D*height k) q ≤ n; omega) hp hu hz
  exact ⟨F,o,g,t,T.small j hj,ho,hg⟩

lemma connected (hc : A.IsStronglyConnected) (hs : A.IsSynchronizing)
    (ho : FewOrbits A r) (hd : BoundedFibers A d) (hd' : 0 < d)
    (hk : 0 < k) (hB : 10*k ≤ B) (hg : Gap r d (10*k) B)
    (hn : threshold r (d^r*(d*B)) k ≤ Fintype.card Q) :
    k*A.resetThreshold ≤ 2*Fintype.card Q^3 := by
  apply bound_of_no_slow hs
  intro S hS H
  have hb : 0 < d^r*(d*B) := by
    have : 0 < B := by omega
    positivity
  obtain ⟨F,o,g,t,hF,ho,hz,hh,ht⟩ := slow_tests hc ho hk hb hn hS H
  have hn' : 50*k ≤ Fintype.card Q :=
    le_trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)) hn
  exact ht.impossible ho hc hs hd hd' hF (by omega) hB hg hz hh

end TruthMines.Results.OrbitReset
