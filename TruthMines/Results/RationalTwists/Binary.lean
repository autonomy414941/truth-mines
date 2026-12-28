module

public import TruthMines.Core.NumberTheory.PowerFree.BelyiDivisors

/-!
# Binary evaluation and primitive representatives

The homogeneous degree can exceed the degree in the finite chart.
For an odd degree hyperelliptic equation we include the simple root
at infinity by increasing the degree by one.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace RationalTwists

abbrev Point := ℤ × ℤ

def prim (p : Point) := 0 < p.2 ∧ p.1.natAbs.Coprime p.2.natAbs

def ratio (p : Point) : ℚ := p.1 / (p.2 : ℚ)

def reprPt (x : ℚ) : Point := (x.num, x.den)

theorem prim_repr (x : ℚ) : prim (reprPt x) :=
  ⟨by simp only [reprPt]; exact_mod_cast x.den_pos,by simpa [reprPt] using x.reduced⟩

theorem ratio_repr (x : ℚ) : ratio (reprPt x) = x := by
  simpa only [ratio,reprPt,Int.cast_natCast] using Rat.num_div_den x

theorem repr_ratio {p : Point} (hp : prim p) : reprPt (ratio p) = p :=
  Prod.ext (Rat.num_div_eq_of_coprime hp.1 hp.2) (Rat.den_div_eq_of_coprime hp.1 hp.2)

lemma ratio_inj : Set.InjOn ratio {p | prim p} := by
  intro p hp q hq h
  exact (repr_ratio hp).symm.trans ((congrArg reprPt h).trans (repr_ratio hq))

section
variable {R : Type*} [CommRing R]

def bin (F : ℤ[X]) (n : ℕ) (x y : R) :=
  ∑ i ∈ range (n+1), (F.coeff i : R) * x^i * y^(n-i)

lemma bin_map {S : Type*} [CommRing S] (f : R →+* S) (F : ℤ[X]) (n : ℕ) (x y : R) :
    f (bin F n x y) = bin F n (f x) (f y) := by
  simp [bin, map_sum, map_mul, map_pow]

lemma bin_scale (F : ℤ[X]) (n : ℕ) (a x y : R) :
    bin F n (a*x) (a*y) = a^n * bin F n x y := by
  rw [bin,bin,mul_sum]
  apply sum_congr rfl
  intro i hi
  have he : a^n = a^i * a^(n-i) := by rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [mul_pow,mul_pow,he]
  ring

lemma bin_zero (F : ℤ[X]) (n : ℕ) (x : R) : bin F n x 0 = (F.coeff n : R) * x^n := by
  rw [bin,sum_range_succ]
  have h : ∑ i ∈ range n, (F.coeff i : R) * x^i * 0^(n-i) = 0 := by
    exact sum_eq_zero fun i hi => by rw [zero_pow (Nat.sub_pos_of_lt (mem_range.mp hi)).ne',mul_zero]
  rw [h,zero_add,Nat.sub_self,pow_zero,mul_one]

end

lemma bin_eval {K : Type*} [Field K] {F : ℤ[X]} {n : ℕ} (hn : F.natDegree ≤ n)
    (x : K) {y : K} (hy : y ≠ 0) :
    bin F n x y = y^n * (F.map (Int.castRingHom K)).eval (x/y) := by
  rw [bin,eval_map,eval₂_eq_sum_range' _ (Nat.lt_succ_iff.mpr hn),mul_sum]
  apply sum_congr rfl
  intro i hi
  have he : y^n = y^i * y^(n-i) := by rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [div_pow,he,eq_intCast]
  field_simp

def form (F : ℤ[X]) (n : ℕ) (p : Point) : ℤ := bin F n p.1 p.2

def ratPoly (F : ℤ[X]) := F.map (Int.castRingHom ℚ)

variable {F G : ℤ[X]} {n m : ℕ} {p : Point}

lemma cast_form (F : ℤ[X]) (n : ℕ) (p : Point) (R : Type*) [CommRing R] :
    (form F n p : R) = bin F n (p.1 : R) (p.2 : R) :=
  bin_map (Int.castRingHom R) ..

lemma form_eval (hn : F.natDegree ≤ n) (hp : p.2 ≠ 0) :
    (form F n p : ℚ) = (p.2 : ℚ)^n * (ratPoly F).eval (ratio p) := by
  rw [cast_form, bin_eval hn _ (by exact_mod_cast hp)]
  rfl

lemma form_mul (hn : F.natDegree ≤ n) (hm : G.natDegree ≤ m) (hp : p.2 ≠ 0) :
    form (F*G) (n+m) p = form F n p * form G m p := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul,form_eval (natDegree_mul_le.trans (Nat.add_le_add hn hm)) hp,
    form_eval hn hp,form_eval hm hp,ratPoly,Polynomial.map_mul,eval_mul,pow_add]
  unfold ratPoly
  ring

lemma form_raise (hn : F.natDegree ≤ n) (k : ℕ) (hp : p.2 ≠ 0) :
    form F (n+k) p = form F n p * p.2^k := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul,Int.cast_pow,form_eval (hn.trans (Nat.le_add_right ..)) hp,
    form_eval hn hp,pow_add]
  ring

lemma ratPoly_degree (F : ℤ[X]) : (ratPoly F).natDegree = F.natDegree :=
  natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective F

lemma finite_zeros (hF : F ≠ 0) (hn : F.natDegree ≤ n) :
    {p | prim p ∧ form F n p = 0}.Finite := by
  have h : ratPoly F ≠ 0 := (Polynomial.map_ne_zero_iff (f := Int.castRingHom ℚ)
    (by exact Int.cast_injective)).mpr hF
  apply ((ratPoly F).roots.toFinset.finite_toSet.image reprPt).subset
  intro p hp
  obtain ⟨hp,he⟩ := hp
  refine ⟨_,?_,repr_ratio hp⟩
  have hz := form_eval hn hp.1.ne'
  rw [he,Int.cast_zero] at hz
  simp only [SetLike.mem_coe,Multiset.mem_toFinset,mem_roots h,IsRoot.def]
  exact (mul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hp.1.ne'))

end RationalTwists
