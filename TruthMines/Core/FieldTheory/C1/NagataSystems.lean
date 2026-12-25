/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.C1.DiophantineDimension
public import Mathlib.Data.Fin.Embedding

/-! Nagata, "Note on a paper of Lang concerning quasi algebraic
closure", 1957, Theorem 1a: a homogeneous system over a C_i field
has a nonzero zero when n > r*d^i. The repeated substitution of
an anisotropic system into an anisotropic form gives the proof. -/

@[expose] public noncomputable section
open MvPolynomial

namespace TruthMines.Core.FieldTheory.C1

set_option backward.isDefEq.respectTransparency false
universe u v
variable {K : Type u} [Field K]

/-- One block substitution of a genuine polynomial system into an
anisotropic form. All unused outer variables are set to zero.
It multiplies the degree by d and gives n * floor(M/r) variables. -/
theorem exists_anisotropic_block_substitution
    {r n d M D : ℕ} (hr : 0 < r)
    (p : MvPolynomial (Fin M) K) (hp : p.IsHomogeneous D) (ha : IsAnisotropic p)
    (f : Fin r → MvPolynomial (Fin n) K) (hf : ∀ j, (f j).IsHomogeneous d)
    (hz : ∀ x : Fin n → K, (∀ j, eval x (f j) = 0) → x = 0) :
    ∃ g : MvPolynomial (Fin (n*(M/r))) K, g.IsHomogeneous (D*d) ∧ IsAnisotropic g := by
  classical
  let t := M/r
  let U := Fin t × Fin n
  let W := Fin t × Fin r
  let e : W ↪ Fin M := (Fintype.equivFin W).toEmbedding.trans
    (Fin.castLEEmb (by
      simp only [W,Fintype.card_prod,Fintype.card_fin]
      dsimp [t]
      exact Nat.div_mul_le_self _ _))
  let p0 (w : W) : MvPolynomial U K := rename (fun k => (w.1,k)) (f w.2)
  let b (j : Fin M) : MvPolynomial U K :=
    if h : ∃ w, e w = j then p0 h.choose else 0
  have hb (w : W) : b (e w) = p0 w := by
    unfold b
    rw [dif_pos ⟨w,rfl⟩]
    apply congrArg p0
    exact e.injective (Classical.choose_spec (show ∃ z, e z = e w from ⟨w,rfl⟩))
  have bh (j : Fin M) : (b j).IsHomogeneous d := by
    unfold b
    split_ifs
    · exact (hf _).rename_isHomogeneous
    · exact isHomogeneous_zero _ _ _
  let q := bind₁ b p
  have hq : q.IsHomogeneous (D*d) := by
    simpa only [q,MvPolynomial.aeval_eq_bind₁,Nat.mul_comm] using hp.aeval b bh
  have hqa : IsAnisotropic q := by
    apply anisotropic_bind₁ p ha
    intro x hx
    funext j
    have he (a : Fin r) : eval (fun k => x (j.1,k)) (f a) = 0 := by
      have hh := hx (e (j.1,a))
      rw [hb] at hh
      change eval x (rename (fun k : Fin n => (j.1,k)) (f a)) = 0 at hh
      change eval (x ∘ fun k : Fin n => (j.1,k)) (f a) = 0
      rw [← eval_rename]
      exact hh
    exact congrFun (hz _ he) j.2
  let ee := (Fintype.equivFin U).trans (finCongr (by simp [U,t,Nat.mul_comm] : Fintype.card U = n*(M/r)))
  exact ⟨rename ee q,hq.rename_isHomogeneous,anisotropic_rename ee q hqa⟩

/-- In a field which is not algebraically closed there exist
anisotropic homogeneous forms with arbitrarily many variables,
by repeatedly substituting a binary anisotropic form. -/
theorem exists_large_anisotropic (hK : ¬ IsAlgClosed K) (A : ℕ) :
    ∃ M D : ℕ, A ≤ M ∧ 0 < M ∧ 0 < D ∧
      ∃ p : MvPolynomial (Fin M) K, p.IsHomogeneous D ∧ IsAnisotropic p := by
  obtain ⟨d,hd,f,hf,ha⟩ := exists_anisotropic_binary hK
  induction A with
  | zero => exact ⟨2,d,by omega,by omega,hd,f,hf,ha⟩
  | succ A ih =>
    obtain ⟨M,D,hM,hm,hD,p,hp,hpa⟩ := ih
    obtain ⟨g,hg,hga⟩ := exists_anisotropic_block_substitution (r := 1) (n := 2)
      (by omega) p hp hpa (fun _ => f) (fun _ => hf)
      (fun x hx => ha x (hx 0))
    refine ⟨2*(M/1),D*d,?_,?_,Nat.mul_pos hD hd,g,hg,hga⟩
    · simp; omega
    · simp; omega

/-- Numerical growth for repeated block substitution. The additive
loss of a partial block is absorbed in a fixed initial size. -/
theorem nagata_block_growth {r n q A t M : ℕ}
    (hr : 0 < r) (hq : 0 < q) (hn : r*q < n)
    (hA : A = r*(r*q+q))
    (hM : q^t * (A+t) ≤ M) :
    q^(t+1) * (A+(t+1)) ≤ n*(M/r) := by
  have hpow : 1 ≤ q^t := Nat.one_le_pow _ _ hq
  have hdiv : (r*q+q)*q^t ≤ M/r := (Nat.le_div_iff_mul_le hr).2 (by
    calc
      _ = q^t * A := by rw [hA]; ring
      _ ≤ q^t * (A+t) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      _ ≤ M := hM)
  have hdiv' : q*r+q^(t+1) ≤ M/r := by
    calc
      q*r+q^(t+1) ≤ r*q*q^t+q*q^t := by
        rw [pow_succ,Nat.mul_comm (q^t) q,Nat.mul_comm q r]
        exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left (r*q) hpow) _
      _ = (r*q+q)*q^t := by ring
      _ ≤ _ := hdiv
  have hrem : q*(M%r) ≤ q*r := Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.mod_lt _ hr))
  have hMcalc : q*M = r*q*(M/r)+q*(M%r) := by
    calc
      _ = q*(r*(M/r)+M%r) := congrArg (fun x => q*x) (Nat.div_add_mod M r).symm
      _ = _ := by ring
  calc
    q^(t+1) * (A+(t+1)) = q*(q^t*(A+t))+q^(t+1) := by rw [pow_succ]; ring
    _ ≤ q*M+q^(t+1) := Nat.add_le_add_right (Nat.mul_le_mul_left _ hM) _
    _ = r*q*(M/r)+ (q*(M%r)+q^(t+1)) := by rw [hMcalc,Nat.add_assoc]
    _ ≤ r*q*(M/r)+M/r := Nat.add_le_add_left ((Nat.add_le_add_right hrem _).trans hdiv') _
    _ = (r*q+1)*(M/r) := by ring
    _ ≤ n*(M/r) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hn)

/-- Nagata's theorem for homogeneous systems (Theorem 1a). No
hypothesis about the existence of normic forms of order i is
required. All coordinates are actual homogeneous forms. -/
theorem IsCiField.exists_common_zero {i r n d : ℕ} (hK : IsCiField K i)
    (hd : 0 < d) (hn : r*d^i < n)
    (f : Fin r → MvPolynomial (Fin n) K) (hf : ∀ j, (f j).IsHomogeneous d) :
    ∃ x : Fin n → K, x ≠ 0 ∧ ∀ j, eval x (f j) = 0 := by
  classical
  by_cases hclosed : IsAlgClosed K
  · letI := hclosed
    apply exists_nonzero_common_zero f
    · simp only [Fintype.card_fin]
      have hq : 1 ≤ d^i := Nat.one_le_pow _ _ hd
      exact (by simpa using Nat.mul_le_mul_left r hq : r ≤ r*d^i).trans_lt hn
    · intro j
      exact homogeneous_eval_zero _ (hf j) hd
  by_cases hr : r = 0
  · subst r
    simp at hn
    refine ⟨fun _ => 1,?_ ,fun j => Fin.elim0 j⟩
    intro h
    exact one_ne_zero (congrFun h ⟨0,hn⟩)
  have hr' : 0 < r := Nat.pos_of_ne_zero hr
  by_contra hz
  have hzero (x : Fin n → K) (hh : ∀ j, eval x (f j) = 0) : x = 0 := by
    by_contra hn
    exact hz ⟨x,hn,hh⟩
  let q := d^i
  have hq : 0 < q := pow_pos hd _
  let A := r*(r*q+q)
  obtain ⟨M,D,hM,hm,hD,p,hp,hpa⟩ := exists_large_anisotropic hclosed A
  have hstep (t : ℕ) : ∃ m : ℕ, q^t*(A+t) ≤ m ∧
      ∃ g : MvPolynomial (Fin m) K, g.IsHomogeneous (D*d^t) ∧ IsAnisotropic g := by
    induction t with
    | zero => exact ⟨M,by simpa using hM,p,by simpa using hp,hpa⟩
    | succ t ih =>
      obtain ⟨m,hm,g,hg,hga⟩ := ih
      obtain ⟨g',hg',hga'⟩ := exists_anisotropic_block_substitution hr' g hg hga f hf hzero
      exact ⟨n*(m/r),nagata_block_growth hr' hq hn rfl hm,g',by simpa [pow_succ,mul_assoc] using hg',hga'⟩
  let t := D^i+1
  obtain ⟨m,hm,g,hg,hga⟩ := hstep t
  have hpos : 0 < D*d^t := Nat.mul_pos hD (pow_pos hd _)
  have hlt : (D*d^t)^i < m := by
    calc
      (D*d^t)^i = q^t * D^i := by rw [mul_pow,← pow_mul,Nat.mul_comm t i,pow_mul,mul_comm]
      _ < q^t*(A+t) := Nat.mul_lt_mul_of_pos_left (by dsimp [t]; omega) (pow_pos hq _)
      _ ≤ m := hm
  obtain ⟨x,hx,hgx⟩ := hK m _ hpos hlt g hg
  exact hx (hga x hgx)

/-- The same homogeneous-system theorem for arbitrary finite
variable and equation index types. -/
theorem IsCiField.exists_common_zero_finite {i d : ℕ} (hK : IsCiField K i)
    {ι J : Type v} [Fintype ι] [Fintype J] (hd : 0 < d)
    (hn : Fintype.card J*d^i < Fintype.card ι)
    (f : J → MvPolynomial ι K) (hf : ∀ j, (f j).IsHomogeneous d) :
    ∃ x : ι → K, x ≠ 0 ∧ ∀ j, eval x (f j) = 0 := by
  let e := Fintype.equivFin ι
  let a := Fintype.equivFin J
  let F (j : Fin (Fintype.card J)) := rename e (f (a.symm j))
  obtain ⟨x,hx,hz⟩ := hK.exists_common_zero hd hn F (fun j => (hf (a.symm j)).rename_isHomogeneous)
  refine ⟨x ∘ e,?_ ,?_⟩
  · intro he
    apply hx
    funext j
    have h := congrFun he (e.symm j)
    simpa [Function.comp_apply] using h
  · intro j
    have h := hz (a j)
    change eval x (rename e (f (a.symm (a j)))) = 0 at h
    rw [a.symm_apply_apply] at h
    rwa [← eval_rename]

end TruthMines.Core.FieldTheory.C1
