module

public import TruthMines.Core.NumberTheory.Analytic.Waring.LocalDensity
public import TruthMines.Core.NumberTheory.Analytic.Waring.PrimePowerLifting
public import Mathlib.Combinatorics.Additive.CauchyDavenport
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Local solubility of the classical Waring range

At degree k, 2^k+1 variables suffice uniformly over all prime powers.
For primes not dividing k we use the Cauchy–Davenport theorem and
the actual cardinality of the kth-power residues. At primes dividing k,
a string of ones solves the congruence at the sharp starting depth,
with the classical square-mod-eight boundary handled directly.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace TruthMines.Core.NumberTheory.Analytic

private theorem sum_powers_surjective_prime {p k j : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hj : k ≤ j) (a : ZMod p) : ∃ x : Fin j → ZMod p, ∑ i, x i ^ k = a := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let U : Finset (ZMod p) := univ.erase 0
  let B := U.image (fun x ↦ x ^ k)
  let A := (univ : Finset (ZMod p)).image (fun x ↦ x^k)
  have hA : A = insert 0 B := by
    have hu : (univ : Finset (ZMod p)) = insert 0 U := by
      ext x; simp [U]
    unfold A B
    conv_lhs => rw [hu, image_insert, zero_pow hk.ne']
  have hB0 : (0 : ZMod p) ∉ B := by
    simp [B,U,pow_eq_zero_iff hk.ne']
  have hcard : p - 1 ≤ k * (#A - 1) := by
    have hU : #U = p-1 := by simp [U, ZMod.card]
    rw [hA, card_insert_of_notMem hB0, Nat.add_sub_cancel]
    calc
      _ = #U := hU.symm
      _ = ∑ b ∈ B, #(U.filter fun x ↦ x^k = b) := card_eq_sum_card_image _ _
      _ ≤ ∑ _b ∈ B, k := by
        refine sum_le_sum fun b hb ↦ ?_
        calc
          _ ≤ #(Polynomial.nthRootsFinset k b) := by
            apply card_le_card
            intro x hx
            exact (Polynomial.mem_nthRootsFinset hk b).mpr (mem_filter.mp hx).2
          _ ≤ k := by
            rw [Polynomial.nthRootsFinset_def]
            exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots k b)
      _ = _ := by simp [mul_comm]
  let S (l : ℕ) : Finset (ZMod p) := univ.image (fun x : Fin l → ZMod p ↦ ∑ i, x i^k)
  have hS0 : S 0 = {0} := by ext z; simp [S]
  have hSsucc (l : ℕ) : S (l+1) = A + S l := by
    ext z
    simp only [S,A,mem_image,mem_univ,true_and,Finset.mem_add]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x 0^k,⟨x 0,rfl⟩,∑ i : Fin l, x i.succ^k,⟨fun i ↦ x i.succ,rfl⟩,
        (Fin.sum_univ_succ (fun i : Fin (l+1) ↦ x i ^ k)).symm⟩
    · rintro ⟨a,⟨x,rfl⟩,b,⟨y,rfl⟩,rfl⟩
      exact ⟨Fin.cons x y, by rw [Fin.sum_univ_succ]; simp⟩
  have hAn : A.Nonempty := ⟨0,by rw [hA]; exact mem_insert_self _ _⟩
  have hSn (l : ℕ) : (S l).Nonempty := by
    refine ⟨0,?_⟩
    simp only [S,mem_image,mem_univ,true_and]
    exact ⟨fun _ ↦ 0, by simp [zero_pow hk.ne']⟩
  have hsize (l : ℕ) : min p (l*(#A-1)+1) ≤ #(S l) := by
    induction l with
    | zero => simp [hS0]
    | succ l ih =>
      rw [hSsucc]
      have hcd := ZMod.cauchy_davenport hp hAn (hSn l)
      have hApos := card_pos.mpr hAn
      refine le_trans ?_ hcd
      rw [Nat.succ_mul]
      omega
  have hpj : p ≤ j*(#A-1)+1 := by
    have he := Nat.mul_le_mul_right (#A-1) hj
    omega
  have hfull : S j = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, ZMod.card]
    have h := hsize j
    rwa [min_eq_left hpj] at h
  have ha : a ∈ S j := hfull ▸ mem_univ a
  simpa [S] using ha

theorem sum_ones {R : Type*} [Semiring R] {j k t : ℕ} (hk : 0 < k) (ht : t ≤ j) :
    ∑ i : Fin j, (if i.val < t then (1 : R) else 0)^k = (t : R) := by
  simp_rw [ite_pow, one_pow, zero_pow hk.ne']
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ if n < t then (1:R) else 0), sum_boole]
  have he : (range j).filter (fun i ↦ i<t) = range t := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [he, card_range]

private theorem unit_initial_of_depth_small {q j k : ℕ} (hq : 0 < q) (hj : q ≤ j+1)
    (hk : 0 < k) (n : ℕ) :
    ∃ x : Fin j → ZMod q, 1 + ∑ i, x i ^ k = (n : ZMod q) := by
  let r := (n+q-1)%q
  have hr : r ≤ j := by have h := Nat.mod_lt (n+q-1) hq; dsimp [r]; omega
  refine ⟨fun i ↦ if i.val < r then 1 else 0,?_⟩
  rw [sum_ones hk hr]
  have hq1 : 1 ≤ n+q := by omega
  have hcast : (r : ZMod q) = (n : ZMod q) - 1 := by
    dsimp [r]
    rw [ZMod.natCast_mod, Nat.cast_sub hq1, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, add_zero]
  rw [hcast]
  ring

private theorem unit_initial_square_eight {j : ℕ} (hj : 4 ≤ j) (n : ℕ) :
    ∃ x : Fin j → ZMod 8, 1 + ∑ i, x i ^ 2 = (n : ZMod 8) := by
  let r := (n+7)%8
  have hr : r < 8 := Nat.mod_lt _ (by norm_num)
  have hcast : (r : ZMod 8) = (n : ZMod 8)-1 := by
    dsimp [r]
    rw [ZMod.natCast_mod, Nat.cast_add]
    have : (7 : ZMod 8) = -1 := by decide
    simp only [Nat.cast_ofNat, this, sub_eq_add_neg]
  by_cases h : r ≤ 4
  · refine ⟨fun i ↦ if i.val<r then 1 else 0,?_⟩
    rw [sum_ones (by norm_num) (h.trans hj),hcast]
    ring
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  have hle : r-4 ≤ l := by omega
  refine ⟨Fin.cons 2 (fun i ↦ if i.val<r-4 then 1 else 0),?_⟩
  rw [Fin.sum_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ]
  rw [sum_ones (by norm_num) hle, Nat.cast_sub (by omega : 4≤r),hcast]
  ring

private theorem square_le_two_pow {k : ℕ} (hk : 4 ≤ k) : k*k ≤ 2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith

private theorem four_mul_le_two_pow {k : ℕ} (hk : 4 ≤ k) : 4*k ≤ 2^k := by
  exact (Nat.mul_le_mul_right k hk).trans (square_le_two_pow hk)

private theorem depth_small {p τ m k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hτ : 0 < τ) (hm : 0 < m) (he : k=p^τ*m) (hex : ¬(k=2 ∧ p=2)) :
    p^(waringLiftDepth p τ) ≤ 2^k+1 := by
  have hpk : p^τ ≤ k := by
    rw [he]
    exact Nat.le_mul_of_pos_right _ hm
  have hp' : p ≤ p^τ := by
    conv_lhs => rw [← pow_one p]
    exact Nat.pow_le_pow_right hp.pos hτ
  have hpk' := hp'.trans hpk
  unfold waringLiftDepth
  rw [ite_eq_right hτ.ne']
  by_cases hp2 : p=2
  · simp only [hp2, ite_true]
    have hk4 : 4 ≤ k := by
      subst p
      have hd : 2 ∣ k := by rw [he]; exact dvd_mul_of_dvd_left (dvd_pow_self _ hτ.ne') _
      omega
    rw [pow_add]
    calc
      _ ≤ 4*k := by
        have hpk2 : 2^τ ≤ k := by simpa only [hp2] using hpk
        calc
          _ ≤ k*4 := Nat.mul_le_mul hpk2 (by decide)
          _ = _ := by omega
      _ ≤ _ := (four_mul_le_two_pow hk4).trans (Nat.le_succ _)
  · rw [ite_eq_right hp2]
    by_cases hk4 : 4 ≤ k
    · rw [pow_succ]
      exact (Nat.mul_le_mul hpk hpk').trans ((square_le_two_pow hk4).trans (Nat.le_succ _))
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hk3 : k=3 := by omega
    have hp3' : p=3 := by omega
    have heτ : τ=1 := by
      have hh : τ<2 := by
        by_contra! hh
        have h := Nat.pow_le_pow_right hp.pos hh
        rw [hp3',hk3] at hpk
        norm_num [hp3'] at h
        omega
      omega
    simp [hk3,hp3',heτ]

/-- A solution at the initial local depth with a prescribed first
coordinate 1, for every prime and every integer target. -/
theorem waring_unit_initial_solution {p τ m j k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (he : k=p^τ*m) (hj : 2^k ≤ j) (n : ℕ) :
    ∃ x : Fin j → ZMod (p^(waringLiftDepth p τ)),
      1+∑ i,x i^k = (n : ZMod (p^(waringLiftDepth p τ))) := by
  have hm : 0 < m := by
    by_contra! h
    have : m=0 := by omega
    simp [this] at he
    omega
  by_cases hτ : τ=0
  · rw [show waringLiftDepth p τ = 1 by rw [waringLiftDepth, ite_eq_left hτ], pow_one]
    obtain ⟨x,hx⟩ := sum_powers_surjective_prime hp (by omega : 0<k)
      ((Nat.lt_two_pow_self (n := k)).le.trans hj) ((n : ZMod p)-1)
    exact ⟨x,by rw [hx]; ring⟩
  by_cases hex : k=2 ∧ p=2
  · obtain ⟨rfl,rfl⟩ := hex
    have ht : τ=1 := by
      have hh : 2^τ ≤ 2 := (Nat.le_mul_of_pos_right _ hm).trans_eq he.symm
      have hlt : τ<2 := by
        by_contra! h
        have hp := Nat.pow_le_pow_right (by norm_num : 0<2) h
        norm_num at hp
        omega
      omega
    rw [show waringLiftDepth 2 τ=3 by rw [ht]; decide, show (2:ℕ)^3=8 by decide]
    exact unit_initial_square_eight hj n
  exact unit_initial_of_depth_small (pow_pos hp.pos _)
    ((depth_small hp hk (by omega) hm he hex).trans (by omega)) (by omega) n


/-- For all higher prime powers, freely lift all coordinates except one;
that last coordinate can be chosen to be a unit root. -/
theorem waring_congruence_count_lower {p τ m j k h : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (he : k=p^τ*m) (hm : ¬p ∣ m) (hj : 2^k ≤ j)
    (hh : waringLiftDepth p τ ≤ h) (n : ℕ) :
    (p^(h-waringLiftDepth p τ))^j ≤ waringCongruenceCount k (j+1) n (p^h) := by
  classical
  let γ := waringLiftDepth p τ
  let Q := p^h
  let d := p^γ
  let L := p^(h-γ)
  have hQ : 0 < Q := pow_pos hp.pos _
  have hd : 0 < d := pow_pos hp.pos _
  let : NeZero Q := ⟨hQ.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  have hQe : Q = d*L := by
    dsimp [Q,d,L]
    rw [← pow_add, Nat.add_sub_of_le hh]
  obtain ⟨x,hx⟩ := waring_unit_initial_solution hp hk he hj n
  let b (z : Fin j → Fin L) (i : Fin j) : ℕ := (x i).val + d * (z i).val
  have hb (z : Fin j → Fin L) (i : Fin j) : b z i < Q := by
    have hxlt : (x i).val < d := ZMod.val_lt _
    rw [hQe]
    dsimp [b]
    calc
      _ < d+d*(z i).val := Nat.add_lt_add_right hxlt _
      _ = d*((z i).val+1) := by ring
      _ ≤ d*L := Nat.mul_le_mul_left _ (z i).isLt
  have hcast (z : Fin j → Fin L) (i : Fin j) : (b z i : ZMod d) = x i := by
    simp [b]
  let t (z : Fin j → Fin L) : ℤ := n - ∑ i, (b z i : ℤ)^k
  have hsol (z : Fin j → Fin L) :
      (1 : ℤ)^(p^τ*m) ≡ t z [ZMOD (p : ℤ)^γ] := by
    rw [← Int.natCast_pow, ← ZMod.intCast_eq_intCast_iff]
    change (((1 : ℤ)^(p^τ*m) : ℤ) : ZMod d) = (t z : ZMod d)
    simp only [t,Int.cast_sub,Int.cast_sum,Int.cast_pow,Int.cast_natCast,Int.cast_one,
      one_pow,hcast]
    exact eq_sub_iff_add_eq.mpr hx
  have hroot (z : Fin j → Fin L) : ∃ y : ℤ,
      y^k ≡ t z [ZMOD (p : ℤ)^h] := by
    obtain ⟨y,_,hy⟩ := waring_unit_root_lifting hp hm hh (x := 1)
      (by exact_mod_cast (hp.not_dvd_one : ¬p ∣ (1:ℕ))) (hsol z)
    exact ⟨y,by simpa only [he] using hy⟩
  choose y hy using hroot
  let f (z : Fin j → Fin L) : Fin (j+1) → Fin Q :=
    Fin.cons ⟨(y z : ZMod Q).val,ZMod.val_lt _⟩ (fun i ↦ ⟨b z i,hb z i⟩)
  have hf (z : Fin j → Fin L) : waringResidueValue k (f z) ≡ n [MOD Q] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have heq := hy z
    rw [← Int.natCast_pow, ← ZMod.intCast_eq_intCast_iff] at heq
    change ((y z ^ k : ℤ) : ZMod Q) = (t z : ZMod Q) at heq
    simp only [t,Int.cast_pow,Int.cast_sub,Int.cast_sum,Int.cast_natCast] at heq
    unfold waringResidueValue f
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ, Nat.cast_add, Nat.cast_sum, Nat.cast_pow,
      ZMod.natCast_zmod_val, heq]
    ring
  let g (z : Fin j → Fin L) : {x : Fin (j+1) → Fin Q // waringResidueValue k x ≡ n [MOD Q]} :=
    ⟨f z,hf z⟩
  have hg : Function.Injective g := by
    intro z z' hz
    apply funext
    intro i
    have h := congrArg (fun w : {x : Fin (j+1) → Fin Q // waringResidueValue k x ≡ n [MOD Q]} ↦
      (w.val i.succ).val) hz
    change b z i = b z' i at h
    unfold b at h
    have hh := Nat.add_left_cancel h
    exact Fin.eq_of_val_eq (Nat.eq_of_mul_eq_mul_left hd hh)
  have hcard := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
  exact hcard

/-- Uniform positive lower bound on every sufficiently deep normalized
local density, depending only on the prime and degree/exponent. -/
theorem waringLocalDensity_pos_lower {p τ m j k h : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (he : k=p^τ*m) (hm : ¬p ∣ m) (hj : 2^k ≤ j)
    (hh : waringLiftDepth p τ ≤ h) (n : ℕ) :
    1/((p : ℝ)^(waringLiftDepth p τ))^j ≤
      waringLocalDensity k (j+1) n (p^h) := by
  have hcount := waring_congruence_count_lower hp hk he hm hj hh n
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  let d : ℝ := (p:ℝ)^(waringLiftDepth p τ)
  let L : ℝ := (p:ℝ)^(h-waringLiftDepth p τ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have heq : (p:ℝ)^h = d*L := by
    dsimp [d,L]; rw [←pow_add, Nat.add_sub_of_le hh]
  rw [waringLocalDensity_apply k (j+1) n (pow_pos hp.pos h)]
  push_cast
  change 1/d^j ≤ (p:ℝ)^h * (waringCongruenceCount k (j+1) n (p^h) : ℝ) / ((p:ℝ)^h)^(j+1)
  rw [heq]
  calc
    _ = (d*L) * L^j / (d*L)^(j+1) := by
      rw [pow_succ,mul_pow]
      field_simp
    _ ≤ _ := by
      gcongr
      dsimp [L]
      exact_mod_cast hcount

end TruthMines.Core.NumberTheory.Analytic
