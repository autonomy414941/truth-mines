module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.Orthogonality
public import Mathlib.Data.Finset.Sort

/-! # The Schur character span contains every signed trace polynomial

A signed alternant is zero for colliding exponents, otherwise a
permutation followed by a common integer shift normalizes its
exponents. Multiplication by any signed power sum changes one
alternant column at a time. This gives all trace polynomials, without
an unproved symmetric-polynomial generation theorem.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Finset Matrix
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter

open SUNWeylIntegration CompactHarmonic
variable {N : ℕ}

/-- The zero dominant weight, with its staircase Weyl exponents. -/
def trivialIndex (N : ℕ) : AlternantIndex N :=
  ⟨Fin.val,fun _ _ h => h,fun _ h => h⟩

/-- Every signed alternant is a scalar multiple of an alternant with
strictly increasing nonnegative exponents of minimum zero. The
uniform shift is invisible on the determinant-one torus. -/
theorem alternant_normalized (hN : 0<N) (m : Fin N → ℤ) :
    ∃ (k : AlternantIndex N) (c : ℂ), alternant m = c • alternant (fun i => (k.exp i:ℤ)) := by
  classical
  by_cases hm : Function.Injective m
  · let S := Finset.univ.image m
    have hcard : S.card=N := by simp [S,Finset.card_image_of_injective _ hm]
    let p := S.orderIsoOfFin hcard
    let e0 : Fin N ≃ S := Equiv.ofBijective (fun i => ⟨m i,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) (by
      constructor
      · intro i j h
        exact hm (congrArg Subtype.val h)
      · rintro ⟨x,hx⟩
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
        exact ⟨i,Subtype.ext hi⟩)
    let e : Equiv.Perm (Fin N) := e0.trans p.toEquiv.symm
    let q (i : Fin N) := (p i).val
    have hq : StrictMono q := fun _ _ h => p.strictMono h
    let i0 : Fin N := ⟨0,hN⟩
    let c := q i0
    have hn (i : Fin N) : 0 ≤ q i-c :=
      sub_nonneg.mpr (hq.monotone (show i0 ≤ i from Nat.zero_le _))
    let a (i : Fin N) := (q i-c).toNat
    have ha (i : Fin N) : (a i:ℤ) = q i-c := Int.toNat_of_nonneg (hn i)
    let k : AlternantIndex N := ⟨a,by
      intro i j hij
      have h := hq hij
      rw [← sub_lt_sub_iff_right c,← ha,← ha] at h
      exact_mod_cast h,by
      intro i hi
      have hi0 : i=i0 := Fin.ext hi
      subst i
      simp [a,c]⟩
    have hq_e (j : Fin N) : q (e j)=m j := by
      change ((p (p.toEquiv.symm (e0 j))).val) = _
      change ((p.toEquiv (p.toEquiv.symm (e0 j))).val) = _
      rw [Equiv.apply_symm_apply]
      rfl
    have hm_exp (j : Fin N) : m j = c + (k.exp (e j):ℤ) := by
      change m j = c+(a (e j):ℤ)
      rw [ha,hq_e]
      ring
    refine ⟨k,permSign e,ContinuousMap.ext ?_⟩
    intro t
    let A := Matrix.of fun i j : Fin N => coord t i^(k.exp j:ℤ)
    have he : (Matrix.of fun i j : Fin N => coord t i^m j) =
        Matrix.diagonal (fun i => coord t i^c) * A.submatrix id e := by
      ext i j
      rw [Matrix.diagonal_mul]
      simp only [A,Matrix.submatrix_apply,id_eq,Matrix.of_apply,hm_exp,
        zpow_add₀ (coord_ne_zero t i)]
    change (Matrix.of fun i j : Fin N => coord t i^m j).det = permSign e * A.det
    rw [he,Matrix.det_mul,Matrix.det_diagonal,Finset.prod_zpow,coord_prod,_root_.one_zpow,one_mul,
      Matrix.det_permute']
    rfl
  · have hex : ∃ i j, m i = m j ∧ i ≠ j := by
      by_contra! hh
      exact hm (fun _ _ hij => hh _ _ hij)
    obtain ⟨i,j,hij,hn⟩ := hex
    refine ⟨trivialIndex N,0,ContinuousMap.ext ?_⟩
    intro t
    change (Matrix.of fun a b : Fin N => coord t a^m b).det = 0 * _
    rw [zero_mul]
    apply Matrix.det_zero_of_column_eq hn
    intro a
    simp [hij]

private theorem exponent_add_single (m : Fin N → ℤ) (a : ℤ)
    (j : Fin N) (σ : Equiv.Perm (Fin N)) :
    altExponent (m + Pi.single j a) σ =
      altExponent m σ + Pi.single (σ j) a := by
  funext i
  change m (σ⁻¹ i) + (Pi.single j a : Fin N → ℤ) (σ⁻¹ i) =
    m (σ⁻¹ i)+(Pi.single (σ j) a : Fin N → ℤ) i
  congr 1
  by_cases h : i=σ j
  · subst i
    simp
  · have hn : σ.symm i ≠ j := fun he => h (by simpa using congrArg σ he)
    simp [hn,h]

/-- Multiplication by a signed trace power changes exactly one
alternant exponent at a time. -/
theorem alternant_mul_tracePower (m : Fin N → ℤ) (a : ℤ) :
    alternant m * torusRestrict N (tracePower a) =
      ∑ j : Fin N, alternant (m + Pi.single j a) := by
  ext t
  rw [ContinuousMap.mul_apply,alternant_expansion,torusRestrict_tracePower]
  simp_rw [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  rw [Finset.sum_mul]
  calc
    _ = ∑ σ : Equiv.Perm (Fin N), ∑ j : Fin N,
        permSign σ * (torusMonomial (altExponent m σ) t * coordPower (σ j) a t) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [← Equiv.sum_comp σ (fun j : Fin N => coordPower j a t),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [alternant_expansion]
      simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro σ _
      rw [exponent_add_single,torusMonomial_add,ContinuousMap.mul_apply]

/-- The span of all determinant-one normalized Schur characters. -/
def schurSpan (N : ℕ) : Submodule ℂ C(SUN N,ℂ) :=
  Submodule.span ℂ (Set.range (fun k : AlternantIndex N => schurCharacter k.exp))

private theorem schurSpan_central {f : C(SUN N,ℂ)} (hf : f ∈ schurSpan N) : IsCentral f := by
  rw [isCentral_iff_conj_apply]
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,rfl⟩ := hf
    exact isCentral_iff_conj_apply.mp (schurCharacter_central k.exp)
  | zero => intro g v; rfl
  | add f g _ _ hf hg => intro x v; simp only [ContinuousMap.add_apply,hf x v,hg x v]
  | smul c f _ hf => intro x v; simp only [ContinuousMap.smul_apply,hf x v]

private theorem central_eq_of_weighted (hN : 0<N) (f g : C(SUN N,ℂ))
    (hf : IsCentral f) (hg : IsCentral g)
    (h : ∀ t : Torus N, vandermondeDet N t * f t.val = vandermondeDet N t * g t.val) :
    f=g := by
  have he : Set.EqOn (fun t : Torus N => f t.val) (fun t => g t.val) (regularSet N) := by
    intro t ht
    have hn : vandermondeDet N t ≠ 0 := by
      rw [vandermondeDet_apply,Matrix.det_vandermonde_ne_zero_iff]
      exact ht
    exact mul_left_cancel₀ hn (h t)
  have ht := Continuous.ext_on (dense_regularSet hN) (f.continuous.comp continuous_subtype_val)
    (g.continuous.comp continuous_subtype_val) he
  ext x
  obtain ⟨v,t,hx⟩ := exists_torus_conjugate hN x
  rw [hx,isCentral_iff_conj_apply.mp hf t.val v,isCentral_iff_conj_apply.mp hg t.val v]
  exact congrFun ht t

/-- The ordinary character of the zero dominant weight is the constant one. -/
theorem schurCharacter_trivialIndex (hN : 0<N) :
    schurCharacter (trivialIndex N).exp = (1 : C(SUN N,ℂ)) := by
  apply central_eq_of_weighted hN _ _ (schurCharacter_central _)
    (isCentral_iff_conj_apply.mpr (fun _ _ => rfl))
  intro t
  rw [schurCharacter_alternant hN,ContinuousMap.one_apply,mul_one]
  change (Matrix.of (fun i j : Fin N => coord t i ^ (j.val:ℤ))).det = _
  simp [zpow_natCast,Matrix.vandermonde]

theorem one_mem_schurSpan (hN : 0<N) : (1 : C(SUN N,ℂ)) ∈ schurSpan N := by
  rw [← schurCharacter_trivialIndex hN]
  exact Submodule.subset_span ⟨trivialIndex N,rfl⟩

set_option maxHeartbeats 600000 in
theorem schurSpan_mul_tracePower_generator (hN : 0<N) (a : ℤ) (k : AlternantIndex N) :
    schurCharacter k.exp * tracePower a ∈ schurSpan N := by
  classical
  let m (i : Fin N) := (k.exp i:ℤ)
  choose l c hl using fun j : Fin N => alternant_normalized hN (m+Pi.single j a)
  let F := ∑ j : Fin N, c j • schurCharacter (l j).exp
  have hF : F ∈ schurSpan N :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l j,rfl⟩)
  have he : schurCharacter k.exp * tracePower a = F := by
    apply central_eq_of_weighted hN
    · rw [isCentral_iff_conj_apply]
      intro g v
      simp only [ContinuousMap.mul_apply,isCentral_iff_conj_apply.mp (schurCharacter_central k.exp) g v,
        tracePower_conjugate]
    · exact schurSpan_central hF
    · intro t
      have htrace : alternant m t * tracePower a t.val =
          ∑ j : Fin N, alternant (m+Pi.single j a) t := by
        have h := congrArg (fun f : C(Torus N,ℂ) => f t) (alternant_mul_tracePower m a)
        simpa only [ContinuousMap.mul_apply,torusRestrict_apply,ContinuousMap.sum_apply] using h
      calc
        _ = alternant m t * tracePower a t.val := by
          rw [ContinuousMap.mul_apply,← mul_assoc,schurCharacter_alternant hN]
        _ = _ := htrace
        _ = ∑ j : Fin N, vandermondeDet N t * (c j * schurCharacter (l j).exp t.val) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hl j,ContinuousMap.smul_apply,smul_eq_mul,← schurCharacter_alternant hN]
          ring
        _ = _ := by
          rw [← Finset.mul_sum]
          congr 1
          simp only [F,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]

  exact he ▸ hF

theorem schurSpan_mul_tracePower (hN : 0<N) (a : ℤ) {f : C(SUN N,ℂ)}
    (hf : f ∈ schurSpan N) : f*tracePower a ∈ schurSpan N := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,rfl⟩ := hf
    exact schurSpan_mul_tracePower_generator hN a k
  | zero => simp
  | add f g _ _ hf hg => rw [add_mul]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hf

/-- Every finite signed trace-polynomial filtration lies in the span
of the integral virtual Schur characters. -/
theorem traceSpan_le_schurSpan (hN : 0<N) (d : ℕ) : traceSpan N d ≤ schurSpan N := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,hd,rfl⟩
  clear hd
  induction l with
  | nil => exact one_mem_schurSpan hN
  | cons a l ih =>
    rw [traceWord_cons,mul_comm]
    exact schurSpan_mul_tracePower hN a ih

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
