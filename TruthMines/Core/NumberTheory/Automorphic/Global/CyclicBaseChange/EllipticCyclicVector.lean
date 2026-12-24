/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.EllipticNorm
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.MatrixHilbert90
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # Cyclic vectors for actual rational elliptic twisted matrices -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

section
open Matrix Polynomial Module Function
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

variable {E : Type*} [Field E]
variable {V U : Type*} [AddCommGroup V] [AddCommGroup U] [Module E V] [Module E U]

/-- Coefficient transport through a commuting semilinear map, with no
diagonalization of the linear endomorphisms. -/
private theorem aeval_intertwine
    (s : E →+* E) (N : Module.End E V) (M : Module.End E U) (T : V →+ U)
    (hsm : ∀ c x, T (c • x) = s c • T x) (hc : ∀ x, T (N x) = M (T x))
    (p : E[X]) (x : V) : T ((aeval N p) x) = (aeval M (p.map s)) (T x) := by
  have hpow (k : ℕ) (y : V) : T ((N^k) y) = (M^k) (T y) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,hc,ih]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add,map_add,LinearMap.add_apply,hp,hq]
  | monomial k c =>
    rw [Polynomial.map_monomial,aeval_monomial,aeval_monomial,
      Module.End.mul_apply,Module.End.mul_apply,Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    simp only [LinearMap.smul_apply,Module.End.one_apply,hsm,hpow]

variable {F : Type*} [Field F] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
variable [Module F V] [IsScalarTower F E V] [FiniteDimensional E V]

/-- The characteristic polynomial of the norm is irreducible over the
base field. Any nonzero invariant E-subspace of a semilinear map
commuting with that norm must then be the full space. In particular
the argument does not assume the characteristic polynomial remains
irreducible over E. -/
private theorem invariantSubmodule_eq_top
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤)
    (N : Module.End E V) (T : Module.End F V) (hinj : Injective T)
    (hsm : ∀ c : E, ∀ x, T (c • x) = σ c • T x)
    (hc : ∀ x, T (N x) = N (T x))
    (p : F[X]) (hp : p.Monic ∧ Irreducible p)
    (hdeg : p.natDegree = Module.finrank E V)
    (hann : aeval N (p.map (algebraMap F E)) = 0)
    (W : Submodule E V) (hW : W ≠ ⊥)
    (hN : ∀ x ∈ W, N x ∈ W) (hT : ∀ x ∈ W, T x ∈ W) : W = ⊤ := by
  classical
  let N' : Module.End E W := N.restrict hN
  let T' : Module.End F W :=
    { toFun x := ⟨T x,hT x x.property⟩
      map_add' x y := Subtype.ext (T.map_add x y)
      map_smul' c x := Subtype.ext (T.map_smul c x) }
  let _ : FiniteDimensional F W := FiniteDimensional.trans F E W
  have hTs : Surjective T' :=
    LinearMap.surjective_of_injective (fun x y h => Subtype.ext (hinj (congrArg Subtype.val h)))
  have hsm' (c : E) (x : W) : T' (c • x) = σ c • T' x :=
    Subtype.ext (hsm c x)
  have hc' (x : W) : T' (N' x) = N' (T' x) := Subtype.ext (hc x)
  let q := minpoly E N'
  have hqmon : q.Monic := minpoly.monic (LinearMap.isIntegral N')
  have hqeval : aeval N' q = 0 := minpoly.aeval E N'
  have hqfix : q.map σ.toRingHom = q := by
    have he : aeval N' (q.map σ.toRingHom) = 0 := by
      apply LinearMap.ext
      intro y
      obtain ⟨x,rfl⟩ := hTs y
      have ht := aeval_intertwine σ.toRingHom N' N' T'.toAddMonoidHom hsm' hc' q x
      change T' ((aeval N' q) x) = (aeval N' (q.map σ.toRingHom)) (T' x) at ht
      simp only [hqeval,LinearMap.zero_apply,map_zero] at ht
      simpa only [LinearMap.zero_apply] using ht.symm
    apply eq_of_monic_of_dvd_of_natDegree_le hqmon (hqmon.map _)
      (minpoly.dvd E N' he)
    rw [hqmon.natDegree_map]
  have hfixed (z : E) (hz : σ z = z) : z ∈ Set.range (algebraMap F E) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F:=F) z).mpr
    intro τ
    obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hσ.symm ▸ Subgroup.mem_top τ)
    exact MulAction.mem_fixedBy_zpow (show z ∈ MulAction.fixedBy E σ from hz) m
  obtain ⟨r,hr⟩ := (Polynomial.mem_lifts q).mp
    ((Polynomial.lifts_iff_coeff_lifts q).mpr fun j => hfixed _ (by change σ.toRingHom (q.coeff j) = _; rw [← coeff_map,hqfix]))
  have hrmon : r.Monic := ((algebraMap F E).injective.monic_map_iff).mpr (hr.symm ▸ hqmon)
  have hrann : aeval N' (p.map (algebraMap F E)) = 0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have he := aeval_intertwine (RingHom.id E) N' N W.subtype.toAddMonoidHom
      (fun c x=>rfl) (fun x=>rfl) (p.map (algebraMap F E)) x
    simpa [Polynomial.map_id,hann] using he
  have hrdvd : r ∣ p := (Polynomial.map_dvd_map _ (algebraMap F E).injective hrmon).mp
    (by rw [hr]; exact minpoly.dvd E N' hrann)
  have hrne : r ≠ 1 := by
    intro hrone
    have hqone : q = 1 := by rw [← hr,hrone,Polynomial.map_one]
    obtain ⟨x,hxW,hxne⟩ := W.ne_bot_iff.mp hW
    have h := congrArg (fun f : Module.End E W => f ⟨x,hxW⟩) hqeval
    rw [hqone,map_one,Module.End.one_apply,LinearMap.zero_apply] at h
    exact hxne (congrArg Subtype.val h)
  obtain ⟨s,hs⟩ := hrdvd
  rcases hp.2.isUnit_or_isUnit hs with hu | hsU
  · exact (hrne (hrmon.eq_one_of_isUnit hu)).elim
  · have hrdegree : r.natDegree = p.natDegree := by
      rw [hs,natDegree_mul hrmon.ne_zero hsU.ne_zero,natDegree_eq_zero_of_isUnit hsU,add_zero]
    have hqdegree : q.natDegree = p.natDegree := by
      rw [← hr,hrmon.natDegree_map,hrdegree]
    have hle : q.natDegree ≤ Module.finrank E W := by
      rw [← LinearMap.charpoly_natDegree]
      exact natDegree_le_of_dvd (LinearMap.minpoly_dvd_charpoly N') (LinearMap.charpoly_monic N').ne_zero
    rw [hqdegree,hdeg] at hle
    exact Submodule.eq_top_of_finrank_eq (le_antisymm W.finrank_le hle)

/-- Every nonzero vector is cyclic for the actual semilinear map if its
linear power has the full base-field irreducible characteristic
polynomial. No disjointness of the characteristic field and E is used. -/
private theorem iterate_linearIndependent
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤)
    (N : Module.End E V) (T : Module.End F V) (hinj : Injective T)
    (hsm : ∀ c : E, ∀ x, T (c • x) = σ c • T x)
    (d : ℕ) (hpow : ∀ x, N x = (T^[d]) x)
    (p : F[X]) (hp : p.Monic ∧ Irreducible p)
    (hdeg : p.natDegree = Module.finrank E V)
    (hann : aeval N (p.map (algebraMap F E)) = 0)
    (x : V) (hx : x ≠ 0) :
    LinearIndependent E (fun j : Fin (Module.finrank E V) => (T^[j.val]) x) := by
  have hc (y : V) : T (N y) = N (T y) := by
    rw [hpow,hpow,← Function.iterate_succ_apply' (f:=T) d y,Function.iterate_succ_apply]
  have hnon (k : ℕ) (hk : k < Module.finrank E V) :
      (T^[k]) x ∉ Submodule.span E (Set.range fun j : Fin k => (T^[j.val]) x) := by
    intro hm
    cases k with
    | zero => exact hx (by simpa using hm)
    | succ k =>
      let W := Submodule.span E (Set.range fun j : Fin (k+1) => (T^[j.val]) x)
      have hxW : x ∈ W := Submodule.subset_span ⟨0,rfl⟩
      have hW : W ≠ ⊥ := by
        intro he
        rw [he,Submodule.mem_bot] at hxW
        exact hx hxW
      have hT (y) (hy : y ∈ W) : T y ∈ W := by
        induction hy using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨j,rfl⟩ := hz
          rw [← Function.iterate_succ_apply' (f:=T) j.val x]
          by_cases hj : j.val+1 < k+1
          · exact Submodule.subset_span ⟨⟨j.val+1,hj⟩,rfl⟩
          · have he : j.val+1=k+1 := by omega
            change (T^[j.val+1]) x ∈ W
            rw [he]
            exact hm
        | zero => simp
        | add y z hy hz ihy ihz => rw [map_add]; exact W.add_mem ihy ihz
        | smul c y hy ih => rw [hsm]; exact W.smul_mem _ ih
      have hN (y) (hy : y ∈ W) : N y ∈ W := by
        have hi (l : ℕ) : (T^[l]) y ∈ W := by
          induction l with
          | zero => exact hy
          | succ l ih => rw [Function.iterate_succ_apply']; exact hT _ ih
        rw [hpow]
        exact hi d
      have htop := invariantSubmodule_eq_top σ hσ N T hinj hsm hc p hp hdeg hann W hW hN hT
      have hle := finrank_le_of_span_eq_top htop
      simp only [Fintype.card_fin] at hle
      omega
  have hli (k : ℕ) (hk : k ≤ Module.finrank E V) :
      LinearIndependent E (fun j : Fin k => (T^[j.val]) x) := by
    induction k with
    | zero => exact linearIndependent_empty_type
    | succ k ih =>
      rw [linearIndependent_finSucc']
      exact ⟨ih (by omega),hnon k (by omega)⟩
  exact hli _ le_rfl
end

section
open Matrix Polynomial Module Function
open scoped Classical
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

variable (σ : Gal(E/F)) (n : ℕ)
local notation "V" => Fin n → E
local notation "B" => GeneralLinearGroup (Fin n) E

/-- The existing semilinear matrix action, as a linear endomorphism over
the fixed field. -/
def semilinearEnd (a : B) : Module.End F V where
  __ := semilinearMatrix n σ a
  map_smul' c x := by
    change semilinearMatrix n σ a (c • x) = c • semilinearMatrix n σ a x
    have hs (v : V) : c • v = (algebraMap F E c) • v := by
      ext i
      exact Algebra.smul_def c (v i)
    rw [hs,semilinearMatrix_scalar,σ.commutes,← hs]

private theorem semilinearEnd_injective (a : B) : Injective (semilinearEnd σ n a) := by
  intro x y h
  change (GeneralLinearGroup.toLin a).toLinearEquiv (fun i => σ (x i)) =
    (GeneralLinearGroup.toLin a).toLinearEquiv (fun i => σ (y i)) at h
  have he := (GeneralLinearGroup.toLin a).toLinearEquiv.injective h
  funext i
  exact σ.injective (congrFun he i)

theorem semilinearEnd_iterate_norm (a : B) (x : V) :
    (semilinearEnd σ n a : V → V)^[orderOf σ] x =
      (cyclicNorm σ n a).val *ᵥ x := by
  change (semilinearMatrix n σ a : V → V)^[orderOf σ] x = _
  rw [iterate_semilinearMatrix, pow_orderOf_eq_one]
  rfl

variable [FiniteDimensional F E] [IsGalois F E]

/-- Regular ellipticity of the rational norm class is irreducibility
of the base-field characteristic polynomial. -/
def regularEllipticNorm (hσ : Subgroup.zpowers σ = ⊤) (a : B) : Prop :=
  Irreducible (rationalNormRepresentative σ hσ n a).val.charpoly

/-- An regular elliptic twisted rational matrix has a full cyclic basis from
every nonzero rational vector, even when its norm polynomial splits
over the extension. -/
theorem exists_cyclic_matrix (hσ : Subgroup.zpowers σ = ⊤) (a : B)
    (ha : regularEllipticNorm σ n hσ a) (x : V) (hx : x ≠ 0) :
    ∃ b : B, ∀ j i, b i j = ((semilinearEnd σ n a : V → V)^[j.val] x) i := by
  let N := Matrix.mulVecLin (cyclicNorm σ n a).val
  let p := (rationalNormRepresentative σ hσ n a).val.charpoly
  have hp : p.Monic ∧ Irreducible p := ⟨Matrix.charpoly_monic _,ha⟩
  have hdeg : p.natDegree = Module.finrank E V := by
    simp [p,Matrix.charpoly_natDegree_eq_dim]
  have hchar : N.charpoly = p.map (algebraMap F E) := by
    obtain ⟨b,hb⟩ := isConj_iff.mp (rationalNormRepresentative_spec σ hσ n a)
    have he := congrArg (fun z : B => z.val.charpoly) hb
    change (b.val * (cyclicNorm σ n a).val * (↑b⁻¹ : Matrix (Fin n) (Fin n) E)).charpoly =
      ((rationalNormRepresentative σ hσ n a).val.map (algebraMap F E)).charpoly at he
    rw [GeneralLinearGroup.coe_inv,Matrix.charpoly_units_conj, Matrix.charpoly_map] at he
    exact Matrix.charpoly_mulVecLin _ |>.trans he
  have hli := iterate_linearIndependent σ hσ N (semilinearEnd σ n a)
    (semilinearEnd_injective σ n a) (semilinearMatrix_scalar n σ a)
    (orderOf σ) (fun y => (semilinearEnd_iterate_norm σ n a y).symm)
    p hp hdeg (hchar ▸ LinearMap.aeval_self_charpoly N) x hx
  have hfin : Module.finrank E V = n := by simp
  let f : Fin n → V := fun j => (semilinearEnd σ n a : V → V)^[j.val] x
  have hf : LinearIndependent E f := by
    let e : Fin n ≃ Fin (Module.finrank E V) := finCongr hfin.symm
    exact hli.comp e e.injective
  let b := basisOfLinearIndependentOfCardEqFinrank' f hf (by simp : Fintype.card (Fin n)=Module.finrank E V)
  let e := Pi.basisFun E (Fin n)
  let g : B := ⟨e.toMatrix b,b.toMatrix e,
    (e.toMatrix_mul_toMatrix b e).trans e.toMatrix_self,
    (b.toMatrix_mul_toMatrix e b).trans b.toMatrix_self⟩
  refine ⟨g,?_⟩
  intro j i
  change e.repr (b j) i = f j i
  simp [b,e]
end

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
