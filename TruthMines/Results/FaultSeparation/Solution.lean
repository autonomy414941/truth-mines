module

public import TruthMines.Results.FaultSeparation.Statement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section

namespace TruthMines.Results.FaultSeparation

open Finset Polynomial
open scoped Classical

section Patterns

private theorem treesZero (b) : trees 0 b = {.leaf b} := rfl
private theorem treesSucc (h b) : trees (h+1) b =
    (let S := if b then trees h true ∪ trees h false else trees h true
     (S ×ˢ S).image fun p => Mark.fork b p.1 p.2) := rfl
private theorem leavesLeaf (b) : leaves (.leaf b) = if b then 1 else 0 := rfl
private theorem leavesFork (b x y) : leaves (.fork b x y) = leaves x + leaves y := rfl
private theorem patternsZero : patterns 0 = (X, 1) := rfl
private theorem patternsSucc (h) : patterns (h+1) =
    (((patterns h).1 + (patterns h).2)^2, (patterns h).1^2) := rfl

private def value (b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (b,1)
  | h+1 =>
    let p := value b h
    ((p.1+p.2)^2, p.1^2)

private theorem value_eq (b h : ℕ) : eval b (patterns h).1 = (value b h).1 ∧
    eval b (patterns h).2 = (value b h).2 := by
  induction h with
  | zero => simp [patternsZero, value]
  | succ h ih => simp [patternsSucc, value, eval_pow, ih.1, ih.2]

private theorem digit (b : ℕ) (hb : 0 < b) (k n : ℕ) (c : ℕ → ℕ) (hn : k < n)
    (hc : ∀ i < n, c i < b) :
    ((∑ i ∈ range n, c i * b^i) / b^k) % b = c k := by
  induction k generalizing n c with
  | zero =>
    obtain _ | n := n
    · omega
    rw [sum_range_succ', pow_zero, mul_one, Nat.div_one]
    simp_rw [pow_succ, ← mul_assoc, ← sum_mul]
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hc 0 hn)]
  | succ k ih =>
    obtain _ | n := n
    · omega
    rw [sum_range_succ', pow_zero, mul_one, pow_succ' b k, ← Nat.div_div_eq_div_mul]
    simp_rw [pow_succ, ← mul_assoc, ← sum_mul]
    rw [add_comm, Nat.add_mul_div_right _ _ hb,
      Nat.div_eq_of_lt (hc 0 (by omega)), zero_add]
    exact ih n (fun j => c (j+1)) (by omega) (fun j hj => hc (j+1) (by omega))

private theorem extract (p : ℕ[X]) (k b : ℕ) (h : eval 1 p < b) :
    (eval b p / b^k) % b = p.coeff k := by
  let n := p.natDegree + k + 1
  have hn : p.natDegree < n := by unfold n; omega
  have hb : 0 < b := (Nat.zero_le _).trans_lt h
  rw [eval_eq_sum_range' hn]
  refine digit _ hb _ _ _ (by unfold n; omega) ?_
  intro i hi
  rw [eval_eq_sum_range' hn] at h
  simp only [one_pow, mul_one] at h
  exact lt_of_le_of_lt (single_le_sum (f := p.coeff) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)) h

private def gen (S : Finset Mark) : ℕ[X] := ∑ t ∈ S, X ^ leaves t

private theorem forkSum (S : Finset Mark) (b : Bool) :
    gen ((S ×ˢ S).image fun p => .fork b p.1 p.2) = gen S ^ 2 := by
  have hinj : Function.Injective (fun p : Mark × Mark => Mark.fork b p.1 p.2) := by
    intro p q h
    simp only [Mark.fork.injEq] at h
    exact Prod.ext h.2.1 h.2.2
  rw [gen, sum_image hinj.injOn, sum_product, gen, sq, sum_mul_sum]
  simp only [leavesFork, pow_add]

private def root : Mark → Bool
  | .leaf b | .fork b _ _ => b

private theorem status (h : ℕ) (b : Bool) (t : Mark) (ht : t ∈ trees h b) : root t = b := by
  cases h with
  | zero =>
    rw [treesZero, mem_singleton] at ht
    rw [ht]
    rfl
  | succ h =>
    rw [treesSucc] at ht
    obtain ⟨p, _, rfl⟩ := mem_image.mp ht
    rfl

private theorem generated (h : ℕ) : gen (trees h true) = (patterns h).1 ∧
    gen (trees h false) = (patterns h).2 := by
  induction h with
  | zero => simp [treesZero, gen, patternsZero, leavesLeaf]
  | succ h ih =>
    have hd : Disjoint (trees h true) (trees h false) := by
      refine disjoint_left.mpr fun t ht hf => ?_
      exact (by decide : true ≠ false) ((status h _ t ht).symm.trans (status h _ t hf))
    have hu : gen (trees h true ∪ trees h false) = gen (trees h true) + gen (trees h false) :=
      sum_union hd
    simp only [treesSucc, patternsSucc, Bool.false_eq_true, ↓reduceIte, forkSum, hu, ih.1, ih.2, and_self]

private theorem genCoeff (S : Finset Mark) (k : ℕ) :
    (gen S).coeff k = (S.filter fun t => k = leaves t).card := by
  rw [gen, finsetSum_coeff, card_filter]
  exact sum_congr rfl fun t _ => coeff_X_pow _ _

public theorem distribution : Claim.distribution := by
  intro h k
  rw [← (generated h).1, ← (generated h).2, genCoeff, genCoeff]
  exact ⟨rfl, rfl⟩

public theorem patternCount : Claim.patternCount := by
  have bound : eval 1 (patterns 10).1 < 2^2048 := by
    rw [(value_eq 1 10).1]
    decide +kernel
  have digitEq := extract _ 721 _ bound
  rw [(value_eq _ 10).1] at digitEq
  unfold Claim.patternCount
  rw [← (distribution 10 721).1, ← digitEq]
  decide +kernel

end Patterns

section Signs

private theorem pairTest (p : Bool) (m : Pair) :
    (∑ v : Pair, localPhase p m v) ≠ 0 ↔ p = true ∨ m = (false, false) := by
  obtain ⟨a, b⟩ := m
  cases p <;> cases a <;> cases b <;>
    norm_num [Pair, Fintype.sum_prod_type, Fintype.sum_bool, localPhase, sign]

public theorem survival : Claim.survival := by
  intro Y I _ _ q D hd h p m
  let f := fun v : I → Pair => ∏ i, localPhase (p i) (m i) (v i)
  have split : (∑ y, f (q y)) = (D : ℤ) * (∑ v, f v) := by
    rw [← sum_fiberwise univ q (fun y => f (q y)), mul_sum]
    refine sum_congr rfl fun v _ => ?_
    calc
      _ = ∑ _y ∈ univ.filter (fun y => q y = v), f v := by
        exact sum_congr rfl fun y hy => congrArg _ (mem_filter.mp hy).2
      _ = _ := by rw [sum_const, nsmul_eq_mul, h]
  have hd' : (D : ℤ) ≠ 0 := by positivity
  change (∑ y, f (q y)) ≠ 0 ↔ _
  rw [split, mul_ne_zero_iff, and_iff_right hd']
  unfold f
  rw [← Fintype.prod_sum (fun i => localPhase (p i) (m i)), prod_ne_zero_iff]
  simp [pairTest]

public theorem separate : Claim.separate := by
  intro Y I _ q hq p m n c he
  obtain ⟨y, hy⟩ := hq (fun _ => (false, false))
  have hc : c = 1 := by simpa [hy, localPhase, sign] using (he y).symm
  subst c
  funext i
  have point (v : Pair) : localPhase (p i) (m i) v = localPhase (p i) (n i) v := by
    obtain ⟨x, hx⟩ := hq (fun j => if j = i then v else (false,false))
    have val (k : I → Pair) :
        (∏ j, localPhase (p j) (k j) (q x j)) = localPhase (p i) (k i) v := by
      rw [hx, prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj, localPhase, sign]
      · simp
    simpa only [val, one_mul] using he x
  have h₁ := point (true,false)
  have h₂ := point (false,true)
  have hinj : Function.Injective sign := by
    intro a b heq
    cases a <;> cases b <;> first | rfl | norm_num [sign] at heq
  simp only [localPhase, Bool.and_true, Bool.and_false, Bool.xor_false, Bool.false_xor] at h₁ h₂
  exact Prod.ext (hinj h₁) (hinj h₂)

end Signs

public theorem polar : Claim.polar := by
  intro K I V W _ _ _ _ A J P hJ
  have h₁ := Matrix.rank_mul_ge A.transpose J
  have h₂ := Matrix.rank_mul_ge (A.transpose * J) A
  have h₃ := Matrix.rank_mul_ge P.transpose (A.transpose * J * A)
  have h₄ := Matrix.rank_mul_ge (P.transpose * (A.transpose * J * A)) P
  rw [Matrix.rank_transpose] at h₁ h₃
  omega

public theorem classes : Claim.classes := by
  intro I D C _ M z c B hne hcap
  let R (d : D) := M.filter fun i => z d i ≠ 0
  have cover : M ⊆ univ.biUnion R := by
    intro i hi
    by_contra h
    apply hne i hi
    exact sum_eq_zero fun d hd => by
      by_contra hn
      exact h (mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨hi, hn⟩⟩)
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  rw [sum_mul]
  apply sum_le_sum
  intro d _
  let fibre (j : C) := M.filter fun i => z d i ≠ 0 ∧ c d i = j
  have sub : R d ⊆ ((R d).image (c d)).biUnion fibre := by
    intro i hi
    obtain ⟨hm, hz⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨_, mem_image_of_mem _ hi, mem_filter.mpr ⟨hm, hz, rfl⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ (fun j _ => hcap d j))

public theorem orthogonal : Claim.orthogonal := by
  intro X I _ S e f a b hab
  dsimp only
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
  let u := fun j v => sign (a j && v) * sign (b j && v)
  have localZero : (∑ v, u i v) = 0 := by
    rw [Fintype.sum_bool]
    rcases Bool.eq_false_or_eq_true (a i) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (b i) with hb | hb <;>
      simp [u, sign, ha, hb] at hi ⊢
  have allZero : (∑ v : I → Bool, ∏ j, u j (v j)) = 0 := by
    rw [← Fintype.prod_sum u]
    exact prod_eq_zero (mem_univ i) localZero
  refine sum_eq_zero fun x _ => ?_
  calc
    _ = ∑ w, ∏ j, u j (e x w j) := by
      refine sum_congr rfl fun w _ => ?_
      rw [mul_mul_mul_comm, ← prod_mul_distrib]
      have hh (t) : sign t * sign t = 1 := by cases t <;> norm_num [sign]
      rw [hh, one_mul]
    _ = _ := (Equiv.sum_comp (e x) (fun v => ∏ j, u j (v j))).trans allZero

end TruthMines.Results.FaultSeparation
