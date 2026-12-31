module

public import TruthMines.Results.IntegralOrbits.Chain

/-!
# Doubling is not a symmetry

The largest finite root doubles to a nonroot. In the reverse direction
the smallest finite root halves to a nonroot. Each branch permutation
can account for only finitely many of the pairs (x,2x).
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace IntegralOrbits

open ThreeOrbits

def hits (F : ℤ[X]) (a b : K) : Set ℤ :=
  {x | ∃ M : Mobius, M.preserves F ∧ M.sends (a*x) (b*x)}

private def cross (M : Mobius) (a b : K) : K[X] :=
  C (M.a*a)*X + C M.b - C b*X*(C (M.c*a)*X + C M.d)

private lemma cross_zero {M : Mobius} {a b t : K} :
    (cross M a b).IsRoot t ↔ M.sends (a*t) (b*t) := by
  simp only [IsRoot.def,cross,eval_add,eval_sub,eval_C,eval_mul,eval_X,
    sub_eq_zero,Mobius.sends,mul_assoc]

lemma hits_finite {F : ℤ[X]} (hf : (overQ F).Separable) (hd : 3 ≤ F.natDegree)
    {a b t : K} (ha : valAt F (a*t) = 0) (hb : valAt F (b*t) ≠ 0) :
    (hits F a b).Finite := by
  let T (e : Roots F → Option (Roots F)) := {x : ℤ | ∃ M : Mobius,
    M.preserves F ∧ acts M e ∧ M.sends (a*x) (b*x)}
  have ht (e : Roots F → Option (Roots F)) : (T e).Finite := by
    rcases (T e).eq_empty_or_nonempty with h|⟨_,M,hp,hm,_⟩
    · rw [h]; exact Set.finite_empty
    have hc : cross M a b ≠ 0 := by
      intro he
      have hs : M.sends (a*t) (b*t) := cross_zero.mp (by rw [he,IsRoot.def,eval_zero])
      have hn := M.den_ne hs
      obtain ⟨z,hz,hs'⟩ := (hp _ ha).resolve_left hn
      have hz' : z = b*t := mul_right_cancel₀ hn (hs'.symm.trans hs)
      exact hb (hz' ▸ hz)
    apply ((finite_setOfPred_isRoot hc).preimage (Int.cast_injective (α := K)).injOn).subset
    rintro x ⟨N,_,hn,hs⟩
    exact cross_zero.mpr (same_action hf hd hm hn hs)
  apply (Set.finite_iUnion ht).subset
  rintro x ⟨M,hp,hs⟩
  obtain ⟨e,he⟩ := action_exists hp
  exact Set.mem_iUnion.mpr ⟨e,M,hp,he,hs⟩

lemma forward {n : ℕ} (h : 2 ≤ n) : (hits (chain (n+1)) 1 2).Finite := by
  apply hits_finite (chain_simple _) (by rw [chain_degree]; omega) (t := 2^n)
  · rw [one_mul,chain_root]
    exact ⟨n,by omega,rfl⟩
  rw [← pow_succ',Ne,chain_root]
  rintro ⟨j,hj,he⟩
  have he' : (2:ℕ)^(n+1) = 2^j := by exact_mod_cast he
  exact (pow_right_strictMono₀ (by decide : (1:ℕ) < 2) hj).ne he'.symm

lemma backward {n : ℕ} (h : 2 ≤ n) : (hits (chain (n+1)) 2 1).Finite := by
  apply hits_finite (chain_simple _) (by rw [chain_degree]; omega) (t := 2⁻¹)
  · rw [mul_inv_cancel₀ (by norm_num),chain_root]
    exact ⟨0,by omega,(pow_zero _).symm⟩
  rw [one_mul,Ne,chain_root]
  rintro ⟨j,_,he⟩
  have he' : (2:K)^(j+1) = 1 := by rw [pow_succ,← he,inv_mul_cancel₀ (by norm_num)]
  have he'' : (2:ℕ)^(j+1) = 1 := by exact_mod_cast he'
  exact (one_lt_pow₀ (by decide : (1:ℕ) < 2) (Nat.succ_ne_zero j)).ne he''.symm

lemma separated {F : ℤ[X]} {x : ℤ} (h : x ∉ hits F 1 2 ∪ hits F 2 1) :
    ¬substitution F x (2*x : ℤ) ∧ ¬substitution F (2*x : ℤ) x := by
  constructor
  · intro hs
    obtain ⟨M,hp,he⟩ := substitution_related hs
    exact h (Or.inl ⟨M,hp,by simpa using he⟩)
  intro hs
  obtain ⟨M,hp,he⟩ := substitution_related hs
  exact h (Or.inr ⟨M,hp,by simpa using he⟩)

end IntegralOrbits
