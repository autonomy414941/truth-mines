import TruthMines.CubicSurfaces.ClassesMod
import TruthMines.CubicSurfaces.Primes

/-! # A bounded covering by good reductions -/

open Finset MvPolynomial Filter
open scoped Classical
noncomputable section
namespace CubicSurfaces

def testCost (F : Form) (K d : ℕ) :=
  K + cost K (pderiv 2 F) + (1+liftCost K d+coneCost K d)

lemma cover {X K k : ℕ} (hX : 2 ≤ X) (hk : k+1 ≤ X)
    (hh : 4*X^(K+1) ≤ (X^(K+2)).primeCounting) :
    ∃ t : Finset ℕ, #t = k+1 ∧
      (∀ q ∈ t, q.Prime ∧ 2*X^K < q ∧ q ≤ X^(K+2)) ∧
      ∀ z : ℤ, z ≠ 0 → z.natAbs ≤ X^k → ∃ q ∈ t, ¬ (q : ℤ) ∣ z := by
  obtain ⟨u,hu,hu'⟩ := fresh_primes hh ∅ (by simp)
  have he : X ≤ X^(K+1) := Nat.le_self_pow (by omega) _
  obtain ⟨t,ht,ht'⟩ := exists_subset_card_eq ((hk.trans he).trans hu.ge)
  refine ⟨t,ht',fun q hq => ?_,fun z hz hb => ?_⟩
  · obtain ⟨hp,hl,hb,_⟩ := hu' q (ht hq)
    exact ⟨hp,(show 2*X^K ≤ X^(K+1) from by
      rw [pow_succ']; exact Nat.mul_le_mul_right _ hX).trans_lt hl,hb⟩
  · by_contra! h
    have hc := large_divisors hX hz hb t (fun q hq =>
      ⟨(hu' q (ht hq)).1,he.trans (hu' q (ht hq)).2.1.le,h q hq⟩)
    omega

variable {F : Form} {X K d : ℕ} {p : Curve} {v : Power → ℤ} {s : Finset Point}

lemma regular_card (h : F.IsHomogeneous 3) (hd : p.totalDegree ≤ d)
    (hX : 2 ≤ X) (hx : (d+1)^2 ≤ X) (hk : testCost F K d + 1 ≤ X)
    (hh : 4*X^(K+1) ≤ (X^(K+2)).primeCounting)
    (hv : ∀ m ∈ p.support, (v m).natAbs ≤ X^liftCost K d) (i : Fin 2)
    (hs : ∀ x ∈ s, Chart F (X^K) x ∧ eval x (cone p.totalDegree p.support v) = 0 ∧
      part (cone p.totalDegree p.support v) (ax i) x ≠ 0)
    (hi : Set.InjOn proj s) :
    #s ≤ (testCost F K d+1) * (9*d*X^(K+2)) := by
  let H := cone p.totalDegree p.support v
  obtain ⟨t,ht,hq,hc⟩ := cover hX hk hh
  let f (q : ℕ) := s.filter fun x => ¬ (q : ℤ) ∣ test F H i x
  have he : s ⊆ t.biUnion f := by
    intro x hx'
    obtain ⟨g,_,hz⟩ := hs x hx'
    have hb : (test F H i x).natAbs ≤ X^testCost F K d := by
      rw [test,Int.natAbs_mul,Int.natAbs_mul,testCost,pow_add,pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul (g.small _) (eval_bound hX g.small _))
        (cone_bound hX g.small hd ((support_size hd).trans hx) hv i)
    obtain ⟨q,hq',he⟩ := hc _ (mul_ne_zero (mul_ne_zero g.last g.regular) hz) hb
    exact mem_biUnion.mpr ⟨q,hq',mem_filter.mpr ⟨hx',he⟩⟩
  rw [← ht]
  refine (card_le_card he).trans (card_biUnion_le_card_mul t f _ fun q hm => ?_)
  obtain ⟨hp,hl,hr⟩ := hq q hm
  let : Fact q.Prime := ⟨hp⟩
  refine le_trans ?_ (Nat.mul_le_mul (Nat.mul_le_mul_left 9 hd) hr)
  apply single_prime (i := i) (v := v) (p := p) h hl _ (hi.mono (filter_subset _ _))
  intro x hm
  obtain ⟨hx',he⟩ := mem_filter.mp hm
  exact ⟨(hs x hx').1,(hs x hx').2.1,he⟩

end CubicSurfaces
