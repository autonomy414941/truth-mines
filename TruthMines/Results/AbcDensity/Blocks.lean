module

public import TruthMines.Results.AbcDensity.Simplex

/-!
# Weighted choices of prescribed prime powers

A block contains integers supported on t distinct primes from the
available pool and subject to a log-size budget. Its weight is the
sum of reciprocals of the radicals. Marking one of the t prime factors
makes the recursion injective even as the exponents vary.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory

noncomputable section

namespace TruthMines.Results.AbcDensity

def supported (P : Finset ℕ) (w : ℕ) := 0 < w ∧ w.primeFactors ⊆ P

def block (P : Finset ℕ) (n : ℕ) (Y : ℝ) : Finset ℕ :=
  (Icc 1 ⌊exp Y⌋₊).filter fun w => w.primeFactors ⊆ P ∧ w.primeFactors.card = n

def weight (s : Finset ℕ) : ℝ := ∑ w ∈ s, 1 / (ABC.radical w:ℝ)

variable {P : Finset ℕ} {n p w j : ℕ} {Y H : ℝ}

lemma mem_block : w ∈ block P n Y ↔ supported P w ∧ #w.primeFactors = n ∧ log w ≤ Y := by
  simp only [block,mem_filter,mem_Icc,supported]
  constructor
  · rintro ⟨⟨hw,hh⟩,hp,hc⟩
    exact ⟨⟨hw,hp⟩,hc,(log_le_iff_le_exp (Nat.cast_pos.mpr hw)).mpr
      ((Nat.cast_le.mpr hh).trans (Nat.floor_le (exp_pos Y).le))⟩
  · rintro ⟨⟨hw,hp⟩,hc,hh⟩
    exact ⟨⟨hw,Nat.le_floor ((log_le_iff_le_exp (Nat.cast_pos.mpr hw)).mp hh)⟩,hp,hc⟩

lemma supported.erase_not_dvd (h : supported (P.erase p) w) (hp : p.Prime) : ¬ p ∣ w :=
  fun hd => notMem_erase _ _ (h.2 (Nat.mem_primeFactors.mpr ⟨hp,hd,h.1.ne'⟩))

lemma supported.extend (h : supported (P.erase p) w) (hp : p.Prime) (j : ℕ) :
    (p^(j+1)*w).primeFactors = insert p w.primeFactors ∧
    (p^(j+1)*w).factorization p = j+1 ∧
    ABC.radical (p^(j+1)*w) = p * ABC.radical w := by
  have he : (p^(j+1)*w).primeFactors = insert p w.primeFactors := by
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) h.1.ne',
      Nat.primeFactors_pow _ (by omega),hp.primeFactors,singleton_union]
  refine ⟨he,?_,?_⟩
  · rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) h.1.ne',hp.factorization_pow,
      Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd
        (h.erase_not_dvd hp),add_zero]
  · have hn : p ∉ w.primeFactors := fun h' => notMem_erase _ _ (h.2 h')
    rw [ABC.radical, he,prod_insert hn]
    rfl

private lemma extend_mem (hp : p.Prime) (hp' : p ∈ P) (hh : log p ≤ H)
    (hw : w ∈ block (P.erase p) n (n*H + (Y-j*log p))) :
    p^(j+1)*w ∈ block P (n+1) ((n+1:ℝ)*H + Y) ∧ p ∈ (p^(j+1)*w).primeFactors := by
  obtain ⟨hs,hc,hl⟩ := mem_block.mp hw
  have he := (hs.extend hp j).1
  have hn : p ∉ w.primeFactors := fun h' => notMem_erase _ _ (hs.2 h')
  rw [mem_block,supported,he,card_insert_of_notMem hn,hc]
  refine ⟨⟨⟨Nat.mul_pos (pow_pos hp.pos _) hs.1,
    insert_subset hp' (hs.2.trans (erase_subset ..))⟩,rfl,?_⟩,mem_insert_self ..⟩
  have hp₀ := hp.pos
  have hw₀ := hs.1
  rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow,Nat.cast_succ]
  linarith

private abbrev Step := (_ : ℕ) × ℕ

private def branches (P : Finset ℕ) (p n : ℕ) (H Y : ℝ) : Finset Step :=
  (range (⌊Y / log p⌋₊+1)).sigma fun j => block (P.erase p) n (n*H + (Y-j*log p))

private def join (p : ℕ) (i : Step) := p^(i.1+1) * i.2

private lemma branches_inj (hp : p.Prime) : Set.InjOn (join p) (branches P p n H Y) := by
  rintro ⟨i,u⟩ hi ⟨j,v⟩ hj he
  have hu := (mem_block.mp (mem_sigma.mp hi).2).1
  have hv := (mem_block.mp (mem_sigma.mp hj).2).1
  change p^(i+1)*u = p^(j+1)*v at he
  have hf : i+1 = j+1 := by
    rw [← (hu.extend hp i).2.1, ← (hv.extend hp j).2.1,he]
  obtain rfl := Nat.succ.inj hf
  obtain rfl := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) he
  rfl

private lemma prime_contribution (hp : p.Prime) (hp' : p ∈ P) (hh : log p ≤ H)
    (n : ℕ) (Y : ℝ) :
    (1/(p:ℝ)) * ∑ j ∈ range (⌊Y/log p⌋₊+1),
        weight (block (P.erase p) n (n*H + (Y-j*log p))) ≤
      ∑ w ∈ block P (n+1) ((n+1:ℝ)*H+Y),
        if p ∈ w.primeFactors then 1/(ABC.radical w:ℝ) else 0 := by
  let f (i : Step) := (1/(p:ℝ)) * (1/(ABC.radical i.2:ℝ))
  have he : (∑ i ∈ branches P p n H Y, f i) =
      (1/(p:ℝ)) * ∑ j ∈ range (⌊Y/log p⌋₊+1),
        weight (block (P.erase p) n (n*H + (Y-j*log p))) := by
    rw [branches,sum_sigma]
    simp only [f,weight,mul_sum]
  rw [← he]
  apply sum_le_sum_of_injOn (join p) (branches_inj hp)
  · intro w hw
    obtain ⟨⟨j,u⟩,hu,rfl⟩ := mem_image.mp hw
    exact (extend_mem hp hp' hh (j := j) (mem_sigma.mp hu).2).1
  · rintro ⟨j,u⟩ hu
    have hu' := (mem_sigma.mp hu).2
    have h := (extend_mem hp hp' hh (j := j) hu').2
    have hr := ((mem_block.mp hu').1.extend hp j).2.2
    change p ∈ (join p ⟨j,u⟩).primeFactors at h
    simp only [h, ↓reduceIte]
    dsimp only [f,join] at hr ⊢
    rw [hr,Nat.cast_mul]
    exact le_of_eq (by ring)
  · intro w _ _
    split <;> positivity

theorem block_recursion (hP : ∀ p ∈ P, p.Prime ∧ log p ≤ H) (n : ℕ) (Y : ℝ) :
    (∑ p ∈ P, (1/(p:ℝ)) * ∑ j ∈ range (⌊Y/log p⌋₊+1),
        weight (block (P.erase p) n (n*H + (Y-j*log p)))) ≤
      (n+1:ℝ) * weight (block P (n+1) ((n+1:ℝ)*H+Y)) := by
  apply (sum_le_sum (s := P) (fun p hp => prime_contribution
    (hP p hp).1 hp (hP p hp).2 n Y)).trans
  rw [sum_comm,weight,mul_sum]
  refine sum_le_sum fun w hw => ?_
  obtain ⟨hs,hc,_⟩ := mem_block.mp hw
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs.2,
    sum_const,nsmul_eq_mul,hc,Nat.cast_succ]

end TruthMines.Results.AbcDensity
