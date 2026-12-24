module

public import TruthMines.Core.NumberTheory.PadicHodge.CrystallinePeriod
import Mathlib.Order.KonigLemma
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Integral Frobenius equations

The additive equation on the actual integral tilt is solved by finite-image
descent from approximate integral roots in characteristic zero. The sets of
roots modulo p need not be finite: their images under Frobenius are finite.
This gives the integral input to the crystalline fundamental sequence.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal Polynomial TruthMines.Core.NumberTheory.Arith.Local

variable (p : ℕ) [Fact p.Prime] (C : Type*) [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C] [CompleteSpace C] [IsAlgClosed C]

local notation "O" => integers C
local notation "Q" => O ⧸ span {(p : O)}
local notation "R" => PreTilt O p
local notation "W" => WittVector p R
local notation "q" => Ideal.Quotient.mk (span {(p : O)})

omit [NormedAlgebra ℚ_[p] C] [CompleteSpace C] [IsAlgClosed C] in
private theorem frobPolynomial_monic_degree (a b : O) :
    (X ^ p - Polynomial.C (a : C) * X - Polynomial.C (b : C)).Monic ∧
    (X ^ p - Polynomial.C (a : C) * X - Polynomial.C (b : C)).natDegree = p := by
  have h₁ : (Polynomial.C (a : C) * X).natDegree < (X ^ p : C[X]).natDegree := by
    rw [natDegree_X_pow]
    exact (show (Polynomial.C (a : C) * X).natDegree ≤ 1 by
      simpa using (natDegree_mul_le : (Polynomial.C (a : C) * X).natDegree ≤
        (Polynomial.C (a : C)).natDegree + (X : C[X]).natDegree)).trans_lt
        (Fact.out : p.Prime).one_lt
  have h₂ := (monic_X_pow p : (X ^ p : C[X]).Monic).sub_of_left (degree_lt_degree h₁)
  have hd := natDegree_sub_eq_left_of_natDegree_lt h₁
  have h₃ : (Polynomial.C (b : C)).natDegree <
      (X ^ p - Polynomial.C (a : C) * X).natDegree := by
    rw [hd,natDegree_X_pow,natDegree_C]
    exact (Fact.out : p.Prime).pos
  exact ⟨h₂.sub_of_left (degree_lt_degree h₃), by
    rw [natDegree_sub_eq_left_of_natDegree_lt h₃,hd,natDegree_X_pow]⟩

omit [CompleteSpace C] [NormedAlgebra ℚ_[p] C] [IsAlgClosed C] in
private theorem norm_root_frobPolynomial (a b : O) {z : C}
    (hz : z ^ p - (a : C) * z - (b : C) = 0) : ‖z‖ ≤ 1 := by
  by_contra! h
  have heq : z ^ p = (a : C) * z + (b : C) := by linear_combination hz
  have h₁ : ‖(a : C) * z + (b : C)‖ ≤ ‖z‖ := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) a.prop
    · exact b.prop.trans h.le
  rw [← heq, norm_pow] at h₁
  exact (not_lt_of_ge h₁) (by
    simpa only [pow_one] using pow_lt_pow_right₀ h (Fact.out : p.Prime).one_lt)

omit [NormedAlgebra ℚ_[p] C] [CompleteSpace C] in
private theorem frobPolynomial_root (a b : O) :
    ∃ z : O, z ^ p - a * z - b = 0 := by
  let f : C[X] := X ^ p - Polynomial.C (a : C) * X - Polynomial.C (b : C)
  obtain ⟨hm,hd⟩ : f.Monic ∧ f.natDegree = p := frobPolynomial_monic_degree p C a b
  have hdeg : f.degree ≠ 0 := by
    rw [degree_eq_natDegree hm.ne_zero, hd]
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root f hdeg
  have he : z ^ p - (a : C) * z - (b : C) = 0 := by
    simpa [f, Polynomial.IsRoot.def] using hz
  exact ⟨⟨z, norm_root_frobPolynomial p C a b he⟩, Subtype.ext he⟩

omit [NormedAlgebra ℚ_[p] C] [CompleteSpace C] in
private theorem approximate_frobPolynomial_root (a b y : O)
    (hy : ‖y^p - a*y - b‖ ≤ ‖(p : O)‖) :
    ∃ z : O, z^p - a*z - b = 0 ∧ ‖y-z‖^p ≤ ‖(p : O)‖ := by
  classical
  let f : C[X] := X ^ p - Polynomial.C (a : C) * X - Polynomial.C (b : C)
  obtain ⟨hm,hd⟩ : f.Monic ∧ f.natDegree = p := frobPolynomial_monic_degree p C a b
  have hcard : f.roots.card = p := IsAlgClosed.card_roots_eq_natDegree.trans hd
  have hf : f.Splits := IsAlgClosed.splits _
  have hne : f.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    exact Multiset.card_pos.mp (hcard ▸ (Fact.out : p.Prime).pos)
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image f.roots.toFinset
    (fun z => ‖(y : C)-z‖) hne
  have hzr : z ∈ f.roots := Multiset.mem_toFinset.mp hz
  have he : z^p - (a : C)*z - (b : C) = 0 := by
    simpa [f, Polynomial.IsRoot.def] using (mem_roots hm.ne_zero).mp hzr
  let z₀ : O := ⟨z,norm_root_frobPolynomial p C a b he⟩
  refine ⟨z₀,Subtype.ext he,?_⟩
  have hprod := Multiset.prod_map_le_prod_map₀ (s := f.roots)
    (fun _ => ‖(y : C)-z‖) (fun r => ‖(y : C)-r‖) (by intros; positivity)
    (fun r hr => hmin r (Multiset.mem_toFinset.mpr hr))
  simp only [Multiset.map_const', Multiset.prod_replicate, hcard] at hprod
  have hnorm : (f.roots.map (fun r => ‖(y : C)-r‖)).prod = ‖f.eval (y : C)‖ := by
    change (f.roots.map (fun r => NormedField.toMulRingNorm C ((y : C)-r))).prod = _
    rw [f.roots.prod_hom' (NormedField.toMulRingNorm C) (fun r : C => (y : C)-r)]
    change ‖(f.roots.map (fun r : C => (y : C)-r)).prod‖ = _
    rw [hf.eval_eq_prod_roots_of_monic hm]
  rw [hnorm] at hprod
  exact hprod.trans (by simpa [f] using hy)

omit [CompleteSpace C] in
private theorem frob_roots_image_finite (a b : O) :
    ((fun x : Q => x ^ p) '' {x | x ^ p - q a * x = q b}).Finite := by
  classical
  let f : C[X] := X ^ p - Polynomial.C (a : C) * X - Polynomial.C (b : C)
  have hm : f.Monic := (frobPolynomial_monic_degree p C a b).1
  let T : Set O := {z | (z : C) ∈ f.roots}
  have hT : T.Finite := (Multiset.finite_toSet f.roots).preimage
    (Set.injOn_of_injective Subtype.val_injective)
  apply (hT.image (fun z => (q z)^p)).subset
  rintro u ⟨x,hx,rfl⟩
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  have he : q (y^p-a*y-b) = 0 := by
    change (q y)^p - q a * q y = q b at hx
    rw [map_sub,map_sub,map_pow,map_mul,hx,sub_self]
  have hy := (mem_span_iff_norm_le).mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  obtain ⟨z,hz,hn⟩ := approximate_frobPolynomial_root p C a b y hy
  refine ⟨z, ?_, ?_⟩
  · apply (mem_roots hm.ne_zero).mpr
    change f.eval (z : C) = 0
    have hz' : (z : C)^p - (a : C)*(z : C) - (b : C) = 0 := congrArg (fun t : O => (t : C)) hz
    simpa [f] using hz'
  · have hmem : (y-z)^p ∈ span {(p : O)} := mem_span_iff_norm_le.mpr (by simpa [norm_pow] using hn)
    have hz₁ : q ((y-z)^p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_pow, map_sub, sub_pow_char, sub_eq_zero] at hz₁
    exact hz₁.symm

omit [NormedAlgebra ℚ_[p] C] [CompleteSpace C] in
private theorem frob_roots_nonempty (a b : Q) : ({x | x^p - a*x = b} : Set Q).Nonempty := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨z,hz⟩ := frobPolynomial_root p C a b
  refine ⟨q z, ?_⟩
  change (q z)^p - q a * q z = q b
  simpa only [map_sub,map_pow,map_mul,map_zero,sub_eq_zero] using congrArg q hz

/-- Every inhomogeneous linear Frobenius equation on the integral tilt has a
solution. No algebraic closure assumption on the residue quotient is used. -/
theorem exists_tilt_frobenius_sub_mul_eq (a b : R) :
    ∃ x : R, x^p - a*x = b := by
  classical
  let S (n : ℕ) : Set Q := {x | x^p - PreTilt.coeff n a*x = PreTilt.coeff n b}
  let I (n : ℕ) : Set Q := (fun x : Q => x^p) '' S (n+1)
  have hdown (n : ℕ) {y : Q} (hy : y ∈ S (n+1)) : y^p ∈ S n := by
    change y^p - PreTilt.coeff (n+1) a * y = PreTilt.coeff (n+1) b at hy
    change (y^p)^p - PreTilt.coeff n a * y^p = PreTilt.coeff n b
    have h := congrArg (fun z : Q => z^p) hy
    rwa [sub_pow_char, mul_pow, PreTilt.coeff_pow_p, PreTilt.coeff_pow_p] at h
  have hIs (n : ℕ) : I n ⊆ S n := by
    rintro y ⟨x,hx,rfl⟩
    exact hdown n hx
  have hI (n : ℕ) {y : Q} (hy : y ∈ I (n+1)) : y^p ∈ I n :=
    ⟨y,hIs (n+1) hy,rfl⟩
  have hf (n : ℕ) : (I n).Finite := by
    have h := frob_roots_image_finite p C (untiltRoot (n+1) a) (untiltRoot (n+1) b)
    simpa only [mk_untiltRoot, I, S] using h
  let T (n : ℕ) := ↥(I n)
  let (n : ℕ) : Finite (T n) := (hf n).to_subtype
  let (n : ℕ) : Nonempty (T n) := by
    obtain ⟨y,hy⟩ := frob_roots_nonempty p C (PreTilt.coeff (n+1) a) (PreTilt.coeff (n+1) b)
    exact ⟨⟨y^p, y,hy,rfl⟩⟩
  let π {i j : ℕ} (h : i ≤ j) : T j → T i :=
    Nat.leRecOn (C := fun j => T j → T i) h
      (fun {k} f y => f ⟨(y : Q)^p, hI k y.prop⟩) id
  have hrefl (i : ℕ) (x : T i) : π (le_refl i) x = x := by
    simp [π, Nat.leRecOn_self]
  have hsucc {i j : ℕ} (h : i ≤ j) (x : T (j+1)) :
      π (Nat.le_succ_of_le h) x = π h ⟨(x : Q)^p,hI j x.prop⟩ := by
    simp [π,Nat.leRecOn_succ h]
  have htrans {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : T k) :
      π hij (π hjk x) = π (hij.trans hjk) x := by
    induction hjk with
    | refl => simp [hrefl]
    | @step k h ih => rw [hsucc h,hsucc (hij.trans h)]; exact ih _
  obtain ⟨x,hx⟩ := exists_seq_forall_proj_of_forall_finite π
    (by intro i x; exact hrefl i x) (by intro i j k hij hjk x; exact htrans hij hjk x) (fun _ _ => Set.toFinite _)
  have hcomp (n : ℕ) : (x (n+1) : Q)^p = (x n : Q) := by
    have h := hx (Nat.le_succ n)
    rw [hsucc (le_refl n),hrefl] at h
    exact congrArg Subtype.val h
  let u : R := ⟨fun n => (x n : Q), hcomp⟩
  refine ⟨u,Perfection.ext fun n => ?_⟩
  change PreTilt.coeff n (u^p-a*u) = PreTilt.coeff n b
  rw [map_sub,map_pow,map_mul]
  exact hIs n (x n).prop

local notation "φ" => WittVector.frobeniusEquiv p R

private theorem witt_frobenius_approx (a b : W) :
    ∃ x r : W, b = (φ x-a*x) + (p : W)*r := by
  obtain ⟨x,hx⟩ := exists_tilt_frobenius_sub_mul_eq p C (a.coeff 0) (b.coeff 0)
  let y : W := WittVector.teichmuller p x
  have hy : b - (φ y-a*y) ∈ span {(p : W)} := by
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub,map_sub,map_mul]
    change b.coeff 0 - ((WittVector.frobenius y).coeff 0 - a.coeff 0*y.coeff 0) = 0
    rw [WittVector.coeff_frobenius_charP, WittVector.teichmuller_coeff_zero, hx,sub_self]
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hy
  exact ⟨y,r,by rw [← hr]; ring⟩

/-- The actual integral Witt Frobenius admits every inhomogeneous equation
`φ(x) - a*x = b`. This is the p-adic lift of the tilt equation. -/
theorem exists_witt_frobenius_sub_mul_eq (a b : W) :
    ∃ x : W, φ x - a*x = b := by
  let P : W := p
  let L (x : W) := φ x-a*x
  have hadd (x y : W) : L (x+y) = L x+L y := by
    simp only [L,map_add,mul_add]; ring
  have hsub (x y : W) : L (x-y) = L x-L y := by
    simp only [L,map_sub,mul_sub]; ring
  have hpow (n : ℕ) (x : W) : L (P^n*x) = P^n*L x := by
    simp only [L,P,map_mul,map_pow,map_natCast]; ring
  choose f g hfg using witt_frobenius_approx p C a
  let s (n : ℕ) : W := ∑ i ∈ Finset.range n, P^i * f (g^[i] b)
  have hs (n : ℕ) : b = L (s n) + P^n*g^[n] b := by
    induction n with
    | zero => simp [s,L]
    | succ n ih =>
      have h₂ : s (n+1) = s n + P^n*f (g^[n] b) := Finset.sum_range_succ _ _
      rw [h₂,hadd,hpow,Function.iterate_succ_apply']
      calc b = L (s n) + P^n * g^[n] b := ih
        _ = L (s n) + P^n * (L (f (g^[n] b)) + P*g (g^[n] b)) := by
          rw [← hfg (g^[n] b)]
        _ = _ := by rw [pow_succ]; ring
  have hprec := (WittVector.isAdicCompleteIdealSpanP (p := p) (k := R)).toIsPrecomplete
  have hhaus := (WittVector.isAdicCompleteIdealSpanP (p := p) (k := R)).toIsHausdorff
  obtain ⟨x,hx⟩ := hprec.prec (f := s) (by
    intro m n hmn
    rw [SModEq.sub_mem,smul_eq_mul,mul_top,span_singleton_pow,mem_span_singleton,← dvd_neg,neg_sub]
    change P^m ∣ ∑ i ∈ Finset.range n, _ - ∑ i ∈ Finset.range m, _
    rw [← Finset.sum_range_add_sum_Ico _ hmn,add_sub_cancel_left]
    exact Finset.dvd_sum fun i hi => (pow_dvd_pow P (Finset.mem_Ico.mp hi).1).mul_right _)
  refine ⟨x, Eq.symm (hhaus.eq_iff_smodEq.mpr fun n => ?_)⟩
  have hxn := hx n
  rw [SModEq.sub_mem,smul_eq_mul,mul_top,span_singleton_pow,mem_span_singleton] at hxn ⊢
  obtain ⟨c,hc⟩ := hxn
  refine ⟨g^[n] b + L c,?_⟩
  calc b-L x = (L (s n)+P^n*g^[n] b)-L x := by rw [← hs n]
    _ = P^n*g^[n] b + L (s n-x) := by rw [hsub]; ring
    _ = _ := by rw [hc,hpow]; ring

end TruthMines.Core.NumberTheory.PadicHodge
