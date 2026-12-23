module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.ModularSymbols.UnramifiedHeckePowers
public import Mathlib.Data.Finset.NatDivisors
public import Mathlib.Data.Nat.ModEq

/-!
# Coprime products of integral unramified Hecke operators

Hermite representatives of two coprime positive determinants multiply
to representatives of the product determinant, up to left level
translations. Divisor-factor uniqueness and the residue bijection
give a single occurrence of each representative. This proves the
classical coprime-product identity on the existing integral symbols.

See Stein, *Explicit Approaches to Modular Abelian Varieties*, §2.4.1.
-/

@[expose] public section

open Matrix
open scoped Pointwise MatrixGroups BigOperators

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open HeckeMatrix

noncomputable section

private def residueProduct (a d e : ℕ) (hd : 0 < d) (he : 0 < e) (q : Fin d × Fin e) :
    Fin (d*e) :=
  ⟨(a*q.2.val+q.1.val*e) % (d*e), Nat.mod_lt _ (Nat.mul_pos hd he)⟩

private theorem residueProduct_injective (a d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (hae : Nat.Coprime a e) : Function.Injective (residueProduct a d e hd he) := by
  rintro ⟨u,v⟩ ⟨u',v'⟩ h
  have hm : a*v.val + u.val*e ≡ a*v'.val + u'.val*e [MOD d*e] := congrArg Fin.val h
  have hA : a*v.val + u.val*e ≡ a*v.val [MOD e] := Nat.add_modEq_left_iff.mpr (dvd_mul_left e u.val)
  have hB : a*v'.val + u'.val*e ≡ a*v'.val [MOD e] := Nat.add_modEq_left_iff.mpr (dvd_mul_left e u'.val)
  have hv : v = v' := Fin.ext <| (Nat.ModEq.cancel_left_of_coprime hae.symm
    (hA.symm.trans ((Nat.ModEq.of_mul_left d hm).trans hB))).eq_of_lt_of_lt v.isLt v'.isLt
  subst v'
  have hu : u = u' := Fin.ext <| (Nat.ModEq.mul_right_cancel' he.ne'
    (Nat.ModEq.add_left_cancel' (a*v.val) hm)).eq_of_lt_of_lt u.isLt u'.isLt
  exact congrArg (fun b => (b,v)) hu

private noncomputable def residueProductEquiv (a d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (hae : Nat.Coprime a e) : Fin d × Fin e ≃ Fin (d*e) :=
  Equiv.ofBijective (residueProduct a d e hd he)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨residueProduct_injective a d e hd he hae, by simp⟩)

private def divisorProduct (m n : ℕ) (p : ↥m.divisors × ↥n.divisors) : ↥(m*n).divisors :=
  ⟨p.1.val*p.2.val, by
    rw [Nat.divisors_mul]
    exact Finset.mem_mul.mpr ⟨p.1.val,p.1.property,p.2.val,p.2.property,rfl⟩⟩

private noncomputable def divisorProductEquiv (m n : ℕ) (hc : Nat.Coprime m n) :
    ↥m.divisors × ↥n.divisors ≃ ↥(m*n).divisors :=
  Equiv.ofBijective (divisorProduct m n) (by
    constructor
    · intro u v h
      have h1 : (u.1.val,u.2.val) ∈ m.divisors ×ˢ n.divisors :=
        Finset.mem_product.mpr ⟨u.1.property,u.2.property⟩
      have h2 : (v.1.val,v.2.val) ∈ m.divisors ×ˢ n.divisors :=
        Finset.mem_product.mpr ⟨v.1.property,v.2.property⟩
      have h3 : (u.1.val,u.2.val) = (v.1.val,v.2.val) :=
        hc.mul_injOn_divisors h1 h2 (congrArg Subtype.val h)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h3)) (Subtype.ext (congrArg Prod.snd h3))
    · intro u
      have h : u.val ∈ m.divisors * n.divisors := by simpa only [Nat.divisors_mul] using u.property
      obtain ⟨a,ha,b,hb,he⟩ := Finset.mem_mul.mp h
      exact ⟨(⟨a,ha⟩,⟨b,hb⟩), Subtype.ext he⟩)

private def pairSigmaEquiv (m n : ℕ) :
    UnramifiedHeckeIndex m × UnramifiedHeckeIndex n ≃
      Σ d : ↥m.divisors × ↥n.divisors, Fin d.1.val × Fin d.2.val where
  toFun q := ⟨(q.1.1,q.2.1),(q.1.2,q.2.2)⟩
  invFun q := (⟨q.1.1,q.2.1⟩, ⟨q.1.2,q.2.2⟩)
  left_inv := by rintro ⟨⟨d,b⟩,⟨e,c⟩⟩; rfl
  right_inv := by rintro ⟨⟨d,e⟩,⟨b,c⟩⟩; rfl

private theorem div_coprime_divisor (m n : ℕ) (h : Nat.Coprime m n)
    (d : ↥m.divisors) (e : ↥n.divisors) : Nat.Coprime (m/d.val) e.val :=
  (h.coprime_dvd_left ⟨d.val,(Nat.div_mul_cancel (Nat.mem_divisors.mp d.property).1).symm⟩).coprime_dvd_right
    (Nat.mem_divisors.mp e.property).1

/-- The independent labels for m and n are bijective with the normalized
determinant-mn labels when m and n are coprime. -/
private noncomputable def coprimeHeckeIndexEquiv (m n : ℕ) (h : Nat.Coprime m n) :
    UnramifiedHeckeIndex m × UnramifiedHeckeIndex n ≃ UnramifiedHeckeIndex (m*n) :=
  (pairSigmaEquiv m n).trans (Equiv.sigmaCongr (divisorProductEquiv m n h)
    (fun d => residueProductEquiv (m/d.1.val) d.1.val d.2.val
      (Nat.pos_of_mem_divisors d.1.property) (Nat.pos_of_mem_divisors d.2.property) (div_coprime_divisor m n h d.1 d.2)))

private theorem coprimeHecke_representative_mul (m n : ℕ) (h : Nat.Coprime m n)
    (i : UnramifiedHeckeIndex m) (j : UnramifiedHeckeIndex n) :
    unramifiedHeckeRepresentative m i * unramifiedHeckeRepresentative n j =
      translationMatrix (((m/i.1.val)*j.2.val+i.2.val*j.1.val)/(i.1.val*j.1.val) : ℕ) *
        unramifiedHeckeRepresentative (m*n) (coprimeHeckeIndexEquiv m n h (i,j)) := by
  let d := i.1.val
  let e := j.1.val
  let b := i.2.val
  let c := j.2.val
  let q := coprimeHeckeIndexEquiv m n h (i,j)
  have hd : 0 < d := Nat.pos_of_mem_divisors i.1.property
  have he : 0 < e := Nat.pos_of_mem_divisors j.1.property
  have hva : q.1.val = d*e := rfl
  have hvb : q.2.val = ((m/d)*c+b*e) % (d*e) := rfl
  have hfac : m*n = ((m/d)*(n/e))*(d*e) := calc
    _ = ((m/d)*d)*((n/e)*e) := congrArg₂ (· * ·)
      (Nat.div_mul_cancel (Nat.mem_divisors.mp i.1.property).1).symm
      (Nat.div_mul_cancel (Nat.mem_divisors.mp j.1.property).1).symm
    _ = _ := by ring
  have hf : (m*n)/(d*e) = (m/d)*(n/e) := by rw [hfac, Nat.mul_div_cancel _ (mul_pos hd he)]
  have hr : ((m/d)*c+b*e) % (d*e) + (d*e)*(((m/d)*c+b*e)/(d*e)) = (m/d)*c+b*e :=
    Nat.mod_add_div _ _
  change unramifiedHeckeRepresentative m i * unramifiedHeckeRepresentative n j =
    translationMatrix (((m/d)*c+b*e)/(d*e) : ℕ) * unramifiedHeckeRepresentative (m*n) q
  rw [unramifiedHeckeRepresentative_eq m i, unramifiedHeckeRepresentative_eq n j,
    unramifiedHeckeRepresentative_eq (m*n) q, hvb, hva, hf]
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [translationMatrix, Matrix.mul_apply, Fin.sum_univ_two, d,e,b,c]
  exact_mod_cast (hr.symm.trans (by ring))


private theorem cuspQ_unramifiedHeckeRepresentativeAct_mul_coprime (N m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (h : Nat.Coprime m n) (i : UnramifiedHeckeIndex m) (j : UnramifiedHeckeIndex n)
    (x : CuspDegreeZero) :
    cuspQ N ((unramifiedHeckeRepresentativeAct m hm i * unramifiedHeckeRepresentativeAct n hn j) x) =
      cuspQ N (unramifiedHeckeRepresentativeAct (m*n) (mul_pos hm hn) (coprimeHeckeIndexEquiv m n h (i,j)) x) := by
  let z : ℤ := ((((m/i.1.val)*j.2.val+i.2.val*j.1.val)/(i.1.val*j.1.val) : ℕ) : ℤ)
  have hmats : unramifiedHeckeRepresentativeAct m hm i * unramifiedHeckeRepresentativeAct n hn j =
      translAct z * unramifiedHeckeRepresentativeAct (m*n) (mul_pos hm hn) (coprimeHeckeIndexEquiv m n h (i,j)) := by
    unfold unramifiedHeckeRepresentativeAct translAct
    rw [← matrixAct_mul, ← matrixAct_mul]
    exact matrixAct_eq _ _ (coprimeHecke_representative_mul m n h i j)
  rw [hmats]
  exact cuspQ_translAct N z _

/-- For relatively prime positive unramified determinants, the Hecke operators
multiply on the existing integral weight-two modular symbols. -/
theorem weightTwoHecke_mul_of_coprime (N m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hNm : Nat.Coprime N m) (hNn : Nat.Coprime N n) (hmn : Nat.Coprime m n) :
    weightTwoHecke N m hm hNm * weightTwoHecke N n hn hNn =
      weightTwoHecke N (m*n) (mul_pos hm hn) (hNm.mul_right hNn) := by
  apply Representation.Coinvariants.hom_ext
  apply LinearMap.ext
  intro x
  change weightTwoHecke N m hm hNm (weightTwoHecke N n hn hNn (cuspQ N x)) =
    weightTwoHecke N (m*n) (mul_pos hm hn) (hNm.mul_right hNn) (cuspQ N x)
  simp only [weightTwoHecke_apply_mk, map_sum]
  rw [Finset.sum_comm]
  let e := coprimeHeckeIndexEquiv m n hmn
  calc
    _ = ∑ i, ∑ j, cuspQ N (unramifiedHeckeRepresentativeAct (m*n) (mul_pos hm hn) (e (i,j)) x) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        cuspQ_unramifiedHeckeRepresentativeAct_mul_coprime N m n hm hn hmn i j x
    _ = ∑ q : UnramifiedHeckeIndex m × UnramifiedHeckeIndex n,
        cuspQ N (unramifiedHeckeRepresentativeAct (m*n) (mul_pos hm hn) (e q) x) :=
      (Fintype.sum_prod_type (fun q => cuspQ N (unramifiedHeckeRepresentativeAct (m*n) (mul_pos hm hn) (e q) x))).symm
    _ = _ := Equiv.sum_comp e (fun k => cuspQ N (unramifiedHeckeRepresentativeAct (m*n) (mul_pos hm hn) k x))

end

end TruthMines.Core.NumberTheory.EllipticArithmetic
