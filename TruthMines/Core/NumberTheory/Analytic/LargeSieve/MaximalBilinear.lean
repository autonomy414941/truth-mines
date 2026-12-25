module

public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.DyadicIntervals
public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.Multiplicative

/-!
# Maximal bilinear multiplicative large sieve

A hyperbola cutoff selects an antitone family of row prefixes. For each aligned column
block, the rows in which it is maximal form an interval. At a fixed column level these
row intervals are disjoint. Thus two dyadic square functions control every cutoff at once,
even when it is chosen separately for each character.
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic.LargeSieve

open Finset

private def selectedRows (D E : ℕ) (k : ℕ → ℕ) (p : ℕ × ℕ) : Finset ℕ :=
  (Ioc 0 (2^D)).filter fun m => p ∈ maximalDyadic E (Ioc 0 (k m))

private theorem selectedRows_convex {D E : ℕ} {k : ℕ → ℕ}
    (ha : AntitoneOn k (Ioc 0 (2^D) : Set ℕ)) (p : ℕ × ℕ) :
    Set.OrdConnected (selectedRows D E k p : Set ℕ) := by
  constructor
  intro a ha' b hb' x hx
  obtain ⟨hax,hxb⟩ := hx
  obtain ⟨haGrid,haBlock⟩ := mem_filter.mp ha'
  obtain ⟨hbGrid,hbBlock⟩ := mem_filter.mp hb'
  have hxGrid : x ∈ Ioc 0 (2^D) := by
    have hg : Set.OrdConnected ((Ioc 0 (2^D) : Finset ℕ) : Set ℕ) := by rw [coe_Ioc]; exact Set.ordConnected_Ioc
    exact hg.out haGrid hbGrid ⟨hax,hxb⟩
  have hka := ha haGrid hxGrid hax
  have hkb := ha hxGrid hbGrid hxb
  obtain ⟨hpi,_,hu⟩ := mem_maximalDyadic_prefix.mp haBlock
  have hl := (mem_maximalDyadic_prefix.mp hbBlock).2.1
  exact mem_filter.mpr ⟨hxGrid,mem_maximalDyadic_prefix.mpr
    ⟨hpi,hl.trans hkb,hu.elim Or.inl (fun h => Or.inr (hka.trans_lt h))⟩⟩

private theorem selectedRows_disjoint (D E r : ℕ) (k : ℕ → ℕ) :
    (range (2^(E-r)) : Set ℕ).PairwiseDisjoint
      (fun i => selectedRows D E k (r,i)) := by
  intro i _ j _ hij
  change Disjoint (selectedRows D E k (r,i)) (selectedRows D E k (r,j))
  rw [Finset.disjoint_left]
  intro m hm hn
  exact hij (congrArg Prod.snd
    (maximalDyadic_prefix_unique (mem_filter.mp hm).2 (mem_filter.mp hn).2 rfl))

private theorem row_prefix_sum_eq (D E : ℕ) (k : ℕ → ℕ)
    (hk : ∀ m ∈ Ioc 0 (2^D), k m ≤ 2^E) (a b : ℕ → ℂ) :
    ∑ m ∈ Ioc 0 (2^D), a m * ∑ n ∈ Ioc 0 (k m), b n =
      ∑ p ∈ dyadicIndices E, (∑ m ∈ selectedRows D E k p,a m) *
        ∑ n ∈ dyadicBlock p,b n := by
  classical
  calc
    _ = ∑ m ∈ Ioc 0 (2^D), ∑ p ∈ dyadicIndices E,
        if p ∈ maximalDyadic E (Ioc 0 (k m)) then
          a m * ∑ n ∈ dyadicBlock p, b n else 0 := by
      refine sum_congr rfl fun m hm => ?_
      have hsub : Ioc 0 (k m) ⊆ Ioc 0 (2^E) := fun n hn =>
        mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans (hk m hm)⟩
      conv_lhs => rw [← maximalDyadic_cover hsub,
        sum_biUnion (maximalDyadic_pairwiseDisjoint E (Ioc 0 (k m))),mul_sum]
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext p
      exact ⟨fun h => mem_filter.mpr ⟨(mem_maximalDyadic.mp h).1,h⟩,fun h => (mem_filter.mp h).2⟩
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [selectedRows,sum_mul,sum_filter]

private theorem selectedRows_square_le {D E : ℕ} {k : ℕ → ℕ}
    (ha : AntitoneOn k (Ioc 0 (2^D) : Set ℕ)) (a : ℕ → ℂ) :
    ∑ p ∈ dyadicIndices E, ‖∑ m ∈ selectedRows D E k p,a m‖^2 ≤
      2*(D+1)*(E+1)*dyadicSquare D a := by
  rw [sum_dyadicIndices]
  calc
    _ ≤ ∑ r ∈ range (E+1), (2*(D+1):ℝ)*dyadicSquare D a :=
      sum_le_sum fun r _ =>
        interval_family_sq_le (range (2^(E-r))) (fun i => selectedRows D E k (r,i))
          D a (fun i _ => filter_subset _ _) (fun i _ => selectedRows_convex ha (r,i))
          (selectedRows_disjoint D E r k)
    _ = _ := by simp; ring

private theorem norm_row_prefix_sq_le {D E : ℕ} (k : ℕ → ℕ)
    (hk : ∀ m ∈ Ioc 0 (2^D), k m ≤ 2^E)
    (ha : AntitoneOn k (Ioc 0 (2^D) : Set ℕ)) (a b : ℕ → ℂ) :
    ‖∑ m ∈ Ioc 0 (2^D), a m * ∑ n ∈ Ioc 0 (k m), b n‖^2 ≤
      2*(D+1)*(E+1)*dyadicSquare D a * dyadicSquare E b := by
  rw [row_prefix_sum_eq D E k hk]
  let f := fun p => ‖∑ m ∈ selectedRows D E k p,a m‖
  let g := fun p => ‖∑ n ∈ dyadicBlock p,b n‖
  calc
    _ ≤ (∑ p ∈ dyadicIndices E, f p * g p)^2 := by
      gcongr
      simpa [f,g,norm_mul] using norm_sum_le
        (dyadicIndices E) (fun p => (∑ m ∈ selectedRows D E k p,a m) *
          ∑ n ∈ dyadicBlock p,b n)
    _ ≤ (∑ p ∈ dyadicIndices E, f p^2) * dyadicSquare E b :=
      sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (selectedRows_square_le ha a) (dyadicSquare_nonneg E b)


/-- The finite family of primitive characters with positive conductor at most Q. -/
noncomputable def primitiveFamily (Q : ℕ) : Finset (Σ q : ℕ, DirichletCharacter ℂ q) := by
  classical
  exact (Icc 1 Q).sigma (fun q => univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive))

theorem mem_primitiveFamily {Q : ℕ} {z : Σ q : ℕ, DirichletCharacter ℂ q} :
    z ∈ primitiveFamily Q ↔ z.1 ∈ Icc 1 Q ∧ z.2.IsPrimitive := by
  classical
  simp [primitiveFamily,mem_sigma]

/-- A sum over primitive characters with the standard multiplicative large-sieve weight. -/
noncomputable def primitiveWeightedSum (Q : ℕ) (F : (q : ℕ) → DirichletCharacter ℂ q → ℝ) : ℝ :=
  ∑ z ∈ primitiveFamily Q, (z.1 / z.1.totient : ℝ) * F z.1 z.2

open Classical in
theorem primitiveWeightedSum_eq (Q : ℕ) (F : (q : ℕ) → DirichletCharacter ℂ q → ℝ) :
    primitiveWeightedSum Q F =
      ∑ q ∈ Icc 1 Q, (q / q.totient : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, F q χ := by
  simp [primitiveWeightedSum,primitiveFamily,sum_sigma,mul_sum]

theorem primitiveWeightedSum_mono {Q : ℕ} {F G : (q : ℕ) → DirichletCharacter ℂ q → ℝ}
    (h : ∀ q ∈ Icc 1 Q, ∀ χ, χ.IsPrimitive → F q χ ≤ G q χ) :
    primitiveWeightedSum Q F ≤ primitiveWeightedSum Q G := by
  exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
    (h z.1 (mem_primitiveFamily.mp hz).1 z.2 (mem_primitiveFamily.mp hz).2) (by positivity)

theorem primitiveWeightedSum_nonneg {Q : ℕ} {F : (q : ℕ) → DirichletCharacter ℂ q → ℝ}
    (h : ∀ q ∈ Icc 1 Q, ∀ χ, χ.IsPrimitive → 0 ≤ F q χ) :
    0 ≤ primitiveWeightedSum Q F := by
  exact sum_nonneg fun z hz => mul_nonneg (by positivity)
    (h z.1 (mem_primitiveFamily.mp hz).1 z.2 (mem_primitiveFamily.mp hz).2)

theorem primitiveWeightedSum_mul (Q : ℕ) (c : ℝ) (F : (q : ℕ) → DirichletCharacter ℂ q → ℝ) :
    primitiveWeightedSum Q (fun q χ => c*F q χ) = c*primitiveWeightedSum Q F := by
  simp only [primitiveWeightedSum,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem primitiveWeightedSum_add (Q : ℕ) (F G : (q : ℕ) → DirichletCharacter ℂ q → ℝ) :
    primitiveWeightedSum Q (fun q χ => F q χ + G q χ) =
      primitiveWeightedSum Q F + primitiveWeightedSum Q G := by
  simp [primitiveWeightedSum,mul_add,sum_add_distrib]

theorem primitiveWeightedSum_sum {ι : Type*} (Q : ℕ) (S : Finset ι)
    (F : ι → (q : ℕ) → DirichletCharacter ℂ q → ℝ) :
    primitiveWeightedSum Q (fun q χ => ∑ i ∈ S,F i q χ) =
      ∑ i ∈ S, primitiveWeightedSum Q (F i) := by
  simp only [primitiveWeightedSum,mul_sum]
  exact sum_comm

private theorem shift_nat_sum {R : Type*} [AddCommMonoid R] (A l N : ℕ) (f : ℤ → R) :
    ∑ n ∈ Ioc l (l+N), f ((A+n : ℕ) : ℤ) =
      ∑ z ∈ Ioc ((A+l : ℕ) : ℤ) ((A+l : ℕ)+N : ℤ), f z := by
  refine sum_nbij (fun n => ((A+n : ℕ) : ℤ))
    (fun n hn => ?_) (fun a ha b hb he => ?_) (fun z hz => ?_) (fun n _ => rfl)
  · have h := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · change ((A+a:ℕ):ℤ) = ((A+b:ℕ):ℤ) at he
    omega
  · have h := mem_Ioc.mp hz
    refine ⟨z.toNat-A,mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
    change ((A+(z.toNat-A):ℕ):ℤ)=z
    omega

private theorem shifted_nat_sieve (Q A l N : ℕ) (a : ℕ → ℂ) :
    primitiveWeightedSum Q
      (fun q χ => ‖∑ n ∈ Ioc l (l+N), a n * χ ((A+n : ℕ) : ZMod q)‖^2) ≤
      (N-1+(Q:ℝ)^2) * ∑ n ∈ Ioc l (l+N), ‖a n‖^2 := by
  let b : ℤ → ℂ := fun z => a (z.toNat-A)
  have hb (n : ℕ) : b ((A+n : ℕ) : ℤ) = a n := by
    change a ((↑(A+n):ℤ).toNat-A) = a n
    rw [Int.toNat_natCast,Nat.add_sub_cancel_left]
  have he (q : ℕ) (χ : DirichletCharacter ℂ q) :
      (∑ n ∈ Ioc l (l+N), a n * χ ((A+n : ℕ) : ZMod q)) =
        ∑ z ∈ Ioc ((A+l : ℕ) : ℤ) ((A+l : ℕ)+N : ℤ), b z * χ (z : ZMod q) := by
    rw [← shift_nat_sum A l N]
    refine sum_congr rfl fun n _ => ?_
    rw [hb]
    simp
  have he' : (∑ n ∈ Ioc l (l+N), ‖a n‖^2) =
      ∑ z ∈ Ioc ((A+l : ℕ) : ℤ) ((A+l : ℕ)+N : ℤ), ‖b z‖^2 := by
    rw [← shift_nat_sum A l N]
    exact sum_congr rfl fun n _ => by rw [hb]
  rw [primitiveWeightedSum_eq,he']
  simp_rw [he]
  exact multiplicative_large_sieve Q (A+l : ℕ) N b

private theorem dyadic_square_mean_le (Q A D : ℕ) (a : ℕ → ℂ) :
    primitiveWeightedSum Q (fun q χ => dyadicSquare D (fun n => a n * χ ((A+n : ℕ) : ZMod q))) ≤
      (D+1)*(2^D+(Q:ℝ)^2)*∑ n ∈ Ioc 0 (2^D), ‖a n‖^2 := by
  simp only [dyadicSquare,primitiveWeightedSum_sum]
  rw [sum_dyadicIndices]
  calc
    _ ≤ ∑ r ∈ range (D+1), ∑ i ∈ range (2^(D-r)),
          (2^D+(Q:ℝ)^2) * ∑ n ∈ dyadicBlock (r,i), ‖a n‖^2 := by
      refine sum_le_sum fun r hr => sum_le_sum fun i _ => ?_
      have h := shifted_nat_sieve Q A (i*2^r) (2^r) a
      have he : i*2^r + 2^r = (i+1)*2^r := by ring
      rw [he] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (by have hp : (2:ℝ)^r ≤ 2^D := pow_le_pow_right₀ (by norm_num) (by have := mem_range.mp hr; omega)
            push_cast
            linarith)
        (sum_nonneg fun _ _ => sq_nonneg _))
    _ = ∑ r ∈ range (D+1), (2^D+(Q:ℝ)^2)*∑ n ∈ Ioc 0 (2^D), ‖a n‖^2 := by
      refine sum_congr rfl fun r hr => ?_
      rw [← mul_sum,sum_dyadic_level (show r ≤ D by have := mem_range.mp hr; omega)]
    _ = _ := by simp [sum_const,nsmul_eq_mul,mul_assoc]


theorem primitiveWeightedSum_cauchy {Q : ℕ}
    {F G : (q : ℕ) → DirichletCharacter ℂ q → ℝ}
    (hF : ∀ q ∈ Icc 1 Q, ∀ χ, χ.IsPrimitive → 0 ≤ F q χ)
    (hG : ∀ q ∈ Icc 1 Q, ∀ χ, χ.IsPrimitive → 0 ≤ G q χ) :
    primitiveWeightedSum Q (fun q χ => Real.sqrt (F q χ)*Real.sqrt (G q χ)) ≤
      Real.sqrt (primitiveWeightedSum Q F) * Real.sqrt (primitiveWeightedSum Q G) := by
  let f := fun z : Σ q : ℕ, DirichletCharacter ℂ q =>
    Real.sqrt (z.1 / z.1.totient : ℝ)*Real.sqrt (F z.1 z.2)
  let g := fun z : Σ q : ℕ, DirichletCharacter ℂ q =>
    Real.sqrt (z.1 / z.1.totient : ℝ)*Real.sqrt (G z.1 z.2)
  have hfg : ∑ z ∈ primitiveFamily Q, f z*g z =
      primitiveWeightedSum Q (fun q χ => Real.sqrt (F q χ)*Real.sqrt (G q χ)) := by
    refine sum_congr rfl fun z _ => ?_
    dsimp [f,g]
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (by positivity)]
  have hf : ∑ z ∈ primitiveFamily Q, (f z)^2 = primitiveWeightedSum Q F := by
    refine sum_congr rfl fun z hz => ?_
    dsimp [f]
    rw [mul_pow,Real.sq_sqrt (by positivity),
      Real.sq_sqrt (hF z.1 (mem_primitiveFamily.mp hz).1 z.2 (mem_primitiveFamily.mp hz).2)]
  have hg : ∑ z ∈ primitiveFamily Q, (g z)^2 = primitiveWeightedSum Q G := by
    refine sum_congr rfl fun z hz => ?_
    dsimp [g]
    rw [mul_pow,Real.sq_sqrt (by positivity),
      Real.sq_sqrt (hG z.1 (mem_primitiveFamily.mp hz).1 z.2 (mem_primitiveFamily.mp hz).2)]
  have hcs := sum_mul_sq_le_sq_mul_sq (primitiveFamily Q) f g
  rw [hfg,hf,hg] at hcs
  rw [← Real.sqrt_mul (primitiveWeightedSum_nonneg hF)]
  exact Real.le_sqrt_of_sq_le hcs

private def rowLength (A B R Y m : ℕ) : ℕ :=
  min R (Y/(A+m)-B)

private theorem rowLength_antitone (A B R Y D : ℕ) :
    AntitoneOn (rowLength A B R Y) (Ioc 0 (2^D) : Set ℕ) := by
  intro m hm n hn hmn
  have hm0 : 0 < A+m := by have := (mem_Ioc.mp hm).1; omega
  have hd : Y/(A+n) ≤ Y/(A+m) := (Nat.le_div_iff_mul_le hm0).mpr
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_left hmn A)).trans (Nat.div_mul_le_self _ _))
  exact min_le_min_left _ (Nat.sub_le_sub_right hd _)

private theorem rowLength_mem {A B R Y m n : ℕ} (hm : 0 < m) (hn : n ∈ Ioc 0 R) :
    n ∈ Ioc 0 (rowLength A B R Y m) ↔ (A+m)*(B+n) ≤ Y := by
  have hd : B+n ≤ Y/(A+m) ↔ (B+n)*(A+m) ≤ Y :=
    Nat.le_div_iff_mul_le (show 0 < A+m by omega)
  rw [mul_comm (B+n) (A+m)] at hd
  rw [← hd,rowLength,mem_Ioc]
  obtain ⟨hn0,hnR⟩ := mem_Ioc.mp hn
  omega

private theorem hyperbola_eq_row_prefix {q : ℕ} (χ : DirichletCharacter ℂ q)
    (A B D E Y : ℕ) (a b : ℕ → ℂ) :
    (∑ m ∈ Ioc 0 (2^D), ∑ n ∈ Ioc 0 (2^E),
      if (A+m)*(B+n) ≤ Y then
        a m*b n*χ (((A+m)*(B+n) : ℕ) : ZMod q) else 0) =
    ∑ m ∈ Ioc 0 (2^D), (a m*χ ((A+m : ℕ) : ZMod q)) *
      ∑ n ∈ Ioc 0 (rowLength A B (2^E) Y m), b n*χ ((B+n : ℕ) : ZMod q) := by
  classical
  refine sum_congr rfl fun m hm => ?_
  rw [← sum_filter,mul_sum]
  refine sum_congr ?_ fun n _ => ?_
  · ext n
    constructor
    · intro hn
      exact (rowLength_mem (mem_Ioc.mp hm).1 (mem_filter.mp hn).1).mpr (mem_filter.mp hn).2
    · intro hn
      have hsub : Ioc 0 (rowLength A B (2^E) Y m) ⊆ Ioc 0 (2^E) :=
        fun n hn => mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans (min_le_left _ _)⟩
      exact mem_filter.mpr ⟨hsub hn,(rowLength_mem (mem_Ioc.mp hm).1 (hsub hn)).mp hn⟩
  · rw [Nat.cast_mul,map_mul]
    ring

/-- Maximal bilinear large sieve on shifted dyadic rectangles. The hyperbolic cutoff may
depend arbitrarily on the conductor and character. -/
theorem dyadic_maximal_bilinear_large_sieve (Q A B D E : ℕ) (a b : ℕ → ℂ)
    (Y : (q : ℕ) → DirichletCharacter ℂ q → ℕ) :
    primitiveWeightedSum Q (fun q χ =>
      ‖∑ m ∈ Ioc 0 (2^D), ∑ n ∈ Ioc 0 (2^E),
        if (A+m)*(B+n) ≤ Y q χ then a m*b n*χ (((A+m)*(B+n) : ℕ) : ZMod q) else 0‖) ≤
      2*(D+1)*(E+1)*Real.sqrt ((2^D+(Q:ℝ)^2)*(2^E+(Q:ℝ)^2)*
        (∑ n ∈ Ioc 0 (2^D),‖a n‖^2)*(∑ n ∈ Ioc 0 (2^E),‖b n‖^2)) := by
  let F := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
    dyadicSquare D (fun n => a n*χ ((A+n : ℕ) : ZMod q))
  let G := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
    dyadicSquare E (fun n => b n*χ ((B+n : ℕ) : ZMod q))
  have hF (q) (χ : DirichletCharacter ℂ q) : 0 ≤ F q χ := dyadicSquare_nonneg _ _
  have hG (q) (χ : DirichletCharacter ℂ q) : 0 ≤ G q χ := dyadicSquare_nonneg _ _
  let L : ℝ := (D+1)*(E+1)
  let U : ℝ := (2^D+(Q:ℝ)^2) * ∑ n ∈ Ioc 0 (2^D), ‖a n‖^2
  let V : ℝ := (2^E+(Q:ℝ)^2) * ∑ n ∈ Ioc 0 (2^E), ‖b n‖^2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hUF : primitiveWeightedSum Q F ≤ (D+1)*U := by
    simpa [F,U,mul_assoc] using dyadic_square_mean_le Q A D a
  have hVG : primitiveWeightedSum Q G ≤ (E+1)*V := by
    simpa [G,V,mul_assoc] using dyadic_square_mean_le Q B E b
  calc
    _ ≤ primitiveWeightedSum Q (fun q χ => Real.sqrt (2*L)*
        (Real.sqrt (F q χ)*Real.sqrt (G q χ))) := by
      apply primitiveWeightedSum_mono
      intro q _ χ _
      rw [hyperbola_eq_row_prefix]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (hF q χ),
        Real.sq_sqrt (hG q χ)]
      simpa [F,G,L,mul_assoc] using norm_row_prefix_sq_le (rowLength A B (2^E) (Y q χ))
        (fun m _ => min_le_left _ _) (rowLength_antitone A B (2^E) (Y q χ) D)
        (fun n => a n*χ ((A+n : ℕ) : ZMod q)) (fun n => b n*χ ((B+n : ℕ) : ZMod q))
    _ ≤ Real.sqrt (2*L)*(Real.sqrt (primitiveWeightedSum Q F)*Real.sqrt (primitiveWeightedSum Q G)) := by
      rw [primitiveWeightedSum_mul]
      exact mul_le_mul_of_nonneg_left (primitiveWeightedSum_cauchy
        (fun q _ χ _ => hF q χ) (fun q _ χ _ => hG q χ)) (by positivity)
    _ ≤ Real.sqrt (2*L)*(Real.sqrt ((D+1)*U)*Real.sqrt ((E+1)*V)) := by
      gcongr
    _ ≤ 2*L*Real.sqrt (U*V) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity : 0 ≤ (D+1)*U),
        Real.sq_sqrt (by positivity : 0 ≤ (E+1)*V),Real.sq_sqrt (mul_nonneg hU hV)]
      dsimp [L] at *
      nlinarith [mul_nonneg (sq_nonneg ((D:ℝ)+1)) (mul_nonneg (sq_nonneg ((E:ℝ)+1)) (mul_nonneg hU hV))]
    _ = _ := by dsimp [L,U,V]; ring_nf


private theorem clog_pow_le_double {M : ℕ} (hM : 1 ≤ M) : 2^Nat.clog 2 M ≤ 2*M := by
  rcases eq_or_lt_of_le hM with h | h
  · subst M
    simp
  · have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    have hc := Nat.clog_pos (by decide : 1 < 2) h
    calc
      _ = 2^((Nat.clog 2 M).pred+1) := by congr 1; exact (Nat.succ_pred_eq_of_pos hc).symm
      _ = 2^((Nat.clog 2 M).pred)*2 := by rw [pow_succ]
      _ ≤ 2*M := by simpa [mul_comm] using Nat.mul_le_mul_right 2 hp.le

/-- The number of dyadic levels is bounded by a constant times one plus the real logarithm. -/
theorem clog_levels_le_log {M : ℕ} (hM : 1 ≤ M) :
    (Nat.clog 2 M : ℝ)+1 ≤ 2*(1+Real.log M) := by
  rcases eq_or_lt_of_le hM with h | h
  · subst M
    norm_num
  · have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    have hc := Nat.clog_pos (by decide : 1 < 2) h
    have hp' : (2:ℝ)^((Nat.clog 2 M).pred) ≤ M := by exact_mod_cast hp.le
    have hlog := Real.log_le_log (by positivity) hp'
    rw [Real.log_pow] at hlog
    have hpred : ((Nat.clog 2 M).pred : ℝ) = (Nat.clog 2 M : ℝ)-1 := by
      have he : (Nat.clog 2 M).pred+1 = Nat.clog 2 M := Nat.succ_pred_eq_of_pos hc
      have he' : ((Nat.clog 2 M).pred : ℝ)+1 = (Nat.clog 2 M : ℝ) := by exact_mod_cast he
      linarith
    have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
      norm_num at h
      exact h
    have hpred0 : 0 ≤ ((Nat.clog 2 M).pred : ℝ) := by positivity
    nlinarith [mul_nonneg hpred0 (sub_nonneg.mpr hlog2)]

private def pad (M : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ := if n ≤ M then a n else 0

private theorem pad_energy {M P : ℕ} (h : M ≤ P) (a : ℕ → ℂ) :
    ∑ n ∈ Ioc 0 P,‖pad M a n‖^2 = ∑ n ∈ Ioc 0 M,‖a n‖^2 := by
  have hs : Ioc 0 M ⊆ Ioc 0 P := fun n hn =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans h⟩
  calc
    _ = ∑ n ∈ Ioc 0 M,‖pad M a n‖^2 := (sum_subset hs (fun n hn hn' => by
      have h' : ¬ n ≤ M := fun hle => hn' (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,hle⟩)
      simp [pad,h'])).symm
    _ = _ := sum_congr rfl fun n hn => by simp [pad,(mem_Ioc.mp hn).2]

private theorem pad_bilinear {q M N P R : ℕ} (hM : M ≤ P) (hN : N ≤ R)
    (χ : DirichletCharacter ℂ q) (A B Y : ℕ) (a b : ℕ → ℂ) :
    (∑ m ∈ Ioc 0 P, ∑ n ∈ Ioc 0 R, if (A+m)*(B+n) ≤ Y then
      pad M a m * pad N b n * χ (((A+m)*(B+n) : ℕ) : ZMod q) else 0) =
    ∑ m ∈ Ioc 0 M, ∑ n ∈ Ioc 0 N, if (A+m)*(B+n) ≤ Y then
      a m*b n*χ (((A+m)*(B+n) : ℕ) : ZMod q) else 0 := by
  classical
  have hsM : Ioc 0 M ⊆ Ioc 0 P := fun m hm =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,(mem_Ioc.mp hm).2.trans hM⟩
  have hsN : Ioc 0 N ⊆ Ioc 0 R := fun n hn =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans hN⟩
  calc
    _ = ∑ m ∈ Ioc 0 M, ∑ n ∈ Ioc 0 R, if (A+m)*(B+n) ≤ Y then
          pad M a m * pad N b n * χ (((A+m)*(B+n) : ℕ) : ZMod q) else 0 :=
      (sum_subset hsM (fun m hm hm' => by
        have h' : ¬m≤M := fun hle => hm' (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,hle⟩)
        simp [pad,h'])).symm
    _ = _ := by
      refine sum_congr rfl fun m hm => ?_
      have he := (sum_subset hsN (f := fun n => if (A+m)*(B+n) ≤ Y then
          pad M a m * pad N b n * χ (((A+m)*(B+n) : ℕ) : ZMod q) else 0)
        (fun n hn hn' => by
          have h' : ¬n≤N := fun hle => hn' (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,hle⟩)
          simp [pad,h'])).symm
      exact he.trans (sum_congr rfl fun n hn => by simp [pad,(mem_Ioc.mp hm).2,(mem_Ioc.mp hn).2])

/-- Maximal bilinear large sieve for arbitrary positive rectangle lengths, with arbitrary
per-character hyperbola cutoffs. Coefficients use offset indices in each interval. -/
theorem maximal_bilinear_large_sieve (Q A B M N : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (a b : ℕ → ℂ) (Y : (q : ℕ) → DirichletCharacter ℂ q → ℕ) :
    primitiveWeightedSum Q (fun q χ =>
      ‖∑ m ∈ Ioc 0 M, ∑ n ∈ Ioc 0 N,
        if (A+m)*(B+n) ≤ Y q χ then a m*b n*χ (((A+m)*(B+n) : ℕ) : ZMod q) else 0‖) ≤
      4*((Nat.clog 2 M : ℝ)+1)*((Nat.clog 2 N : ℝ)+1)*
        Real.sqrt ((M+(Q:ℝ)^2)*(N+(Q:ℝ)^2)*
        (∑ n ∈ Ioc 0 M,‖a n‖^2)*(∑ n ∈ Ioc 0 N,‖b n‖^2)) := by
  let D := Nat.clog 2 M
  let E := Nat.clog 2 N
  have hMP : M ≤ 2^D := Nat.le_pow_clog (by decide) M
  have hNR : N ≤ 2^E := Nat.le_pow_clog (by decide) N
  have hP : (2:ℝ)^D ≤ 2*M := by exact_mod_cast clog_pow_le_double hM
  have hR : (2:ℝ)^E ≤ 2*N := by exact_mod_cast clog_pow_le_double hN
  have h := dyadic_maximal_bilinear_large_sieve Q A B D E (pad M a) (pad N b) Y
  simp_rw [pad_bilinear hMP hNR, pad_energy hMP, pad_energy hNR] at h
  refine h.trans ?_
  let U := ∑ n ∈ Ioc 0 M,‖a n‖^2
  let V := ∑ n ∈ Ioc 0 N,‖b n‖^2
  have hU : 0 ≤ U := sum_nonneg fun _ _ => sq_nonneg _
  have hV : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
  have hs : (2^D+(Q:ℝ)^2)*(2^E+(Q:ℝ)^2)*U*V ≤
      4*((M+(Q:ℝ)^2)*(N+(Q:ℝ)^2)*U*V) := by
    calc
      _ ≤ (2*(M+(Q:ℝ)^2))*(2*(N+(Q:ℝ)^2))*U*V := by
        gcongr <;> linarith [sq_nonneg (Q:ℝ)]
      _ = _ := by ring
  calc
    _ ≤ 2*(D+1)*(E+1)*Real.sqrt (4*((M+(Q:ℝ)^2)*(N+(Q:ℝ)^2)*U*V)) := by
      gcongr
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4 = 2 by
        rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
      dsimp [D,E,U,V]
      ring

end TruthMines.Core.NumberTheory.Analytic.LargeSieve
