import TruthMines.SquarefulTriples.FourPrimes

/-!
# Labels from disjoint pairs of primes
-/

open Filter Finset Real

noncomputable section

namespace SquarefulTriples.Rectangles

variable {u v : ℕ × ℕ} {b : Box} {X : ℝ}

structure PrimePair (u : ℕ × ℕ) : Prop where
  left : u.1.Prime
  right : u.2.Prime
  lt : u.1 < u.2
  oddL : u.1 ≠ 2
  oddR : u.2 ≠ 2

def number (u : ℕ × ℕ) := u.1*u.2

lemma PrimePair.pos (h : PrimePair u) : 0 < number u := Nat.mul_pos h.left.pos h.right.pos

lemma PrimePair.large (h : PrimePair u) : 1 < number u :=
  lt_of_lt_of_le h.left.one_lt (Nat.le_mul_of_pos_right _ h.right.pos)

lemma PrimePair.odd (h : PrimePair u) : ¬2 ∣ number u := by
  rw [number,Nat.prime_two.dvd_mul]
  exact not_or.mpr ⟨fun h₁ => h.oddL ((Nat.prime_dvd_prime_iff_eq Nat.prime_two h.left).mp h₁).symm,
    fun h₂ => h.oddR ((Nat.prime_dvd_prime_iff_eq Nat.prime_two h.right).mp h₂).symm⟩

lemma PrimePair.squarefree (h : PrimePair u) : Squarefree (number u) :=
  Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes h.left h.right).mpr h.lt.ne,
    h.left.squarefree,h.right.squarefree⟩

lemma PrimePair.factors (h : PrimePair u) :
    (number u).primeFactors.erase 2 = {u.1,u.2} := by
  rw [number,Nat.primeFactors_mul h.left.ne_zero h.right.ne_zero,
    h.left.primeFactors,h.right.primeFactors]
  simp [Ne.symm h.oddL,Ne.symm h.oddR]

lemma PrimePair.unique (h : PrimePair u) (k : PrimePair v) (he : number u = number v) :
    u = v := by
  have ha := h.factors
  rw [he,k.factors] at ha
  have hu : u.1 ∈ ({v.1,v.2} : Finset ℕ) := by rw [ha]; simp
  have hv : v.1 ∈ ({u.1,u.2} : Finset ℕ) := by rw [← ha]; simp
  simp at hu hv
  have := h.lt
  have := k.lt
  have hx : u.1 = v.1 := by omega
  apply Prod.ext hx
  unfold number at he
  rw [← hx] at he
  exact Nat.eq_of_mul_eq_mul_left h.left.pos he

structure PrimeBox (b : Box) : Prop where
  lo : PrimePair b.1
  hi : PrimePair b.2
  sep : b.1.2 < b.2.1

lemma prime_pair (h : u ∈ pairs (Gap.block X)) : PrimePair u := by
  obtain ⟨⟨ha,hb⟩,hl⟩ := mem_pairs.mp h
  obtain ⟨pa,oa,_⟩ := Gap.mem_block ha
  obtain ⟨pb,ob,_⟩ := Gap.mem_block hb
  exact ⟨pa,pb,hl,oa,ob⟩

lemma prime_box {c : ℕ → ℕ → Colour} {j : Colour}
    (h : b ∈ boxes c (Gap.block X) (Gap.block (2*X)) j) : PrimeBox b := by
  obtain ⟨⟨ha,hb⟩,_⟩ := (mem_boxes _ _ _).mp h
  refine ⟨prime_pair ha,prime_pair hb,?_⟩
  have hx := (Gap.mem_block (mem_pairs.mp ha).1.2).2.2.2
  have hy := (Gap.mem_block (mem_pairs.mp hb).1.1).2.2.1
  exact_mod_cast (show (b.1.2 : ℝ) < b.2.1 by linarith)

def PrimeBox.form (h : PrimeBox b) : Form := ⟨number b.1,number b.2,1,h.lo.pos,h.hi.pos,one_pos⟩

lemma PrimeBox.inj {a : Box} (h : PrimeBox b) (k : PrimeBox a) (he : h.form = k.form) :
    b = a :=
  Prod.ext (h.lo.unique k.lo (congrArg Form.a he)) (h.hi.unique k.hi (congrArg Form.b he))

lemma PrimeBox.prime (h : PrimeBox b) : (number b.1).Coprime (number b.2) := by
  rw [number,number,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,
    Nat.coprime_mul_iff_right]
  have := h.lo.lt
  have := h.hi.lt
  have := h.sep
  exact ⟨⟨(Nat.coprime_primes h.lo.left h.hi.left).mpr (by omega),
    (Nat.coprime_primes h.lo.left h.hi.right).mpr (by omega)⟩,
    (Nat.coprime_primes h.lo.right h.hi.left).mpr (by omega),
    (Nat.coprime_primes h.lo.right h.hi.right).mpr (by omega)⟩

lemma PrimeBox.reduced (h : PrimeBox b) : Squarefree h.form.weight := by
  exact h.form.squarefree_weight.mpr
    ⟨⟨h.lo.squarefree,h.hi.squarefree,squarefree_one⟩,h.prime,Nat.coprime_one_right _,
      Nat.coprime_one_right _⟩

end SquarefulTriples.Rectangles
