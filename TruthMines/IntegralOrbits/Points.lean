import TruthMines.IntegralOrbits.Pell
import TruthMines.IntegralOrbits.Separation
import TruthMines.IntegralOrbits.Multiplicity

/-!
# Two nontrivial integral points from each Pell argument

Extract the squarefree part of the common factor once. Its two
multipliers are integers and we keep track of the first primitive
representative in order to count distinct twists.
-/

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralOrbits

open ThreeOrbits (substitution)
open IntegralTwists (box mem_box exists_exact exact_signed)
open RationalTwists (form bin prim)

def curve (g : ℕ) := chain (2*g+1)

def two (F : ℤ[X]) (d : ℤ) :=
  ∃ x y z w : ℤ, y ≠ 0 ∧ w ≠ 0 ∧ d*y^2 = F.eval x ∧ d*w^2 = F.eval z ∧ x ≠ z ∧
    ¬substitution F x z ∧ ¬substitution F z x

def labels (F : ℤ[X]) (D : ℝ) : Finset ℤ :=
  (box D).filter (fun d => 0 < d ∧ Squarefree d ∧ two F d)

def base (g : ℕ) := (36*last g)^(2*g+1)

lemma base_gt (g : ℕ) : 1 < base g :=
  one_lt_pow₀ (show 1 < 36*last g by linarith [last_one g]) (Nat.succ_ne_zero _)

lemma paired (g k : ℕ) :
    ∃ d y w : ℤ, 0 < d ∧ Squarefree d ∧ y ≠ 0 ∧ w ≠ 0 ∧
      d*y^2 = (curve g).eval (arg g k) ∧ d*w^2 = (curve g).eval (2*arg g k) ∧
      d ≤ (base g)^(k+1) := by
  let x := arg g k
  let B := (chain (2*g)).eval x
  have hx : 2^(2*g+1) ≤ x := arg_min g k
  have hx' : 2^(2*g) ≤ x := (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
    (Nat.le_succ _)).trans hx
  have hb : 0 < B := (chain_size hx').1
  have ha := mul_pos hb (gap_pos g)
  obtain ⟨r,hr,he⟩ := exists_exact (Int.natAbs_ne_zero.mpr ha.ne') (by decide : 2 ≠ (0:ℕ))
  obtain ⟨d,hf,he⟩ := (exact_signed hr).mp he
  rw [free_two,Int.squarefree_natAbs] at hf
  have hd : 0 < d := pos_of_mul_pos_left (he ▸ ha : 0 < d*(r:ℤ)^2) (sq_nonneg _)
  have hy : 0 < (r:ℤ)*u k := mul_pos (by positivity) (u_pos k)
  have h₁ : d*((r:ℤ)*u k)^2 = (curve g).eval x := by
    have hi : x-2^(2*g) = gap g*u k^2 := by change last g + _ - last g = _; ring
    rw [curve,chain_step,hi,mul_pow,← mul_assoc,← he]
    change B * _ * _ = B * _
    ring
  have h₂ : d*((r:ℤ)*2^g*v k)^2 = (curve g).eval (2*x) := by
    have hi : 2*x-1 = gap g*v k^2 := by
      unfold x arg gap
      linear_combination -(2*last g-1)*pell k
    rw [curve,chain_double,hi,mul_assoc,mul_pow,← mul_assoc,← he,
      show (2:ℤ)^(2*g) = (2^g)^2 by rw [Nat.mul_comm,pow_mul]]
    change B * _ * _ = _ * B * _
    ring
  refine ⟨d,r*u k,r*2^g*v k,hd,hf,hy.ne',(mul_pos (by positivity) (v_pos k)).ne',
    h₁,h₂,?_⟩
  have hl := le_mul_of_one_le_right hd.le (one_le_pow₀ (show 1 ≤ (r:ℤ)*u k from hy) (n := 2))
  rw [h₁] at hl
  apply (hl.trans (chain_size hx).2).trans
  rw [base,← pow_mul,Nat.mul_comm (2*g+1),pow_mul]
  exact pow_le_pow_left₀ (arg_pos g k).le (arg_max g k) _

lemma contribute {g k : ℕ} {D : ℝ}
    (h : arg g k ∉ hits (curve g) 1 2 ∪ hits (curve g) 2 1)
    (hD : (base g : ℝ)^(k+1) ≤ D) :
    ∃ d ∈ labels (curve g) D, represents (curve g) (2*g+2) d (arg g k,1) := by
  obtain ⟨d,y,w,hd,hf,hy,hw,he,he',hle⟩ := paired g k
  have hb : d ∈ box D := by
    rw [mem_box,abs_of_pos (by exact_mod_cast hd : (0:ℝ) < d)]
    exact le_trans (by exact_mod_cast hle) hD
  have ht : two (curve g) d :=
    ⟨_,_,_,_,hy,hw,he,he',by linarith [arg_pos g k],separated h⟩
  refine ⟨d,mem_filter.mpr ⟨hb,hd,hf,ht⟩,by simp [prim],y.natAbs,?_⟩
  have hn : (curve g).natDegree < 2*g+2+1 := by rw [curve,chain_degree]; omega
  rw [Int.natAbs_sq,he,eval_eq_sum_range' hn]
  simp [form,bin]

end IntegralOrbits
