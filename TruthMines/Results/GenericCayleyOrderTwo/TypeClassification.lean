module

public import TruthMines.Results.GenericCayleyOrderTwo.GenericCount

/-! Realizability of a prescribed finite primary group, with the exact
factor-count padding and the constructive nongeneric correspondence. -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.GenericCayleyOrderTwo
open TruthMines.Core.GroupTheory.FiniteAbelianTwoPrimary
open TruthMines.Core.GroupTheory.NaturalMultiples

variable {P : Type*} [AddCommGroup P] [Finite P]

/-- Fixing the doubled target exponent bounds all smaller graph weights.
The finite residue realization preserves the *full* primary group, by
stabilizing the unknown group in one extra binary digit. -/
theorem bounded_nongeneric_realization (d k : ℕ) (q : Vertex d → ℕ) (hq : ¬generic q)
    (hc : connected q) (hk : ∀ x : TwoPrimary (CriticalGroup q), (2^k:ℕ) • x=0) :
    ∃ q' : Vertex d → ℕ, ¬generic q' ∧ connected q' ∧ q' 0=0 ∧
      (∀ v : Vertex d, v≠0 → 0<q' v ∧ q' v≤2^(k+1)) ∧
      Nonempty (TwoPrimary (CriticalGroup q') ≃+ TwoPrimary (CriticalGroup q)) := by
  letI := critical_finite _ _ hc
  let D := ringLaplacian (Residue k) q
  let q' := weightsOfResidue k D
  have hD : augment D=0 := ringLaplacian_aug _
  have hQ : quadratic _ d (redPower k D) := by
    rw [redPower_laplacian,quadratic_ringLap_iff]
    exact hq
  have hc' : connected q' := weightsOfResidue_connected _ _
  letI := critical_finite _ _ hc'
  refine ⟨q',weightsOfResidue_nongeneric _ _ hD hQ,hc',weightsOfResidue_zero _ _,weightsOfResidue_bound _ _,?_⟩
  have hL : ringLaplacian (Residue k) q'=D := ringLap_weightsOfResidue _ _ hD
  let em := (augCokernel_laplacian (R:=Residue k) q').symm.trans
    ((augCokernel_congr _ _ _ _ hL).trans (augCokernel_laplacian q))
  let E : ResidueGroup (k+1) (TwoPrimary (CriticalGroup q')) ≃+ TwoPrimary (CriticalGroup q) :=
    (primary_mod_equiv (A:=CriticalGroup q') (k+1)).trans
      ((integral_critical_mod k q').trans (em.trans ((integral_critical_mod k q).symm.trans
        ((primary_mod_equiv (A:=CriticalGroup q) (k+1)).symm.trans
          (residue_stable (k+1) (killed_mono k (k+1) (by omega) hk))))))
  have hk' := stabilize_one_digit k (primary_uniform_exponent (A:=CriticalGroup q'))
    (killed_transfer E.symm k hk)
  exact ⟨(residue_stable (k+1) (killed_mono k (k+1) (by omega) hk')).symm.trans E⟩

theorem generic_type_necessary (d k : ℕ) (w : Vertex (d+1) → ℕ) (hw : generic w)
    (hc : connected w) (e : TwoPrimary (CriticalGroup w) ≃+ P)
    (hk : ∀ x : Multiple 2 P, (2^k:ℕ) • x=0) : GenericTypeCondition d k P := by
  letI := critical_finite _ _ hc
  constructor
  · rw [← Nat.card_congr (modMultipleCongr 2 e).toEquiv]
    exact generic_binary_count d w hw hc
  · obtain ⟨j,hj⟩ := primary_uniform_exponent (A:=CriticalGroup w)
    obtain ⟨s,hs⟩ := exists_split d _ hw
    obtain ⟨⟨q,hqc,_,hq⟩,hall⟩ := forward_precision d (j+1) w s hs
    letI := critical_finite _ _ hqc
    obtain ⟨hqg,⟨E⟩⟩ := hall q hq
    let f := primary_forward j (killed_mono j (j+1) (by omega) hj) (precision_group_equiv (j+1) E)
    let g := f.symm.trans (multipleCongr 2 e)
    obtain ⟨q',hqg',hqc',hq0',hbd,⟨iso⟩⟩ := bounded_nongeneric_realization d k q hqg hqc (killed_transfer g.symm k hk)
    exact ⟨q',hqg',hqc',hq0',hbd,⟨iso.trans g⟩⟩

theorem primitive_generic_type_sufficient (d : ℕ) (hP : ∀ p : P, ∃ k : ℕ, (2^k:ℕ) • p=0)
    (hcard : Nat.card (ModMultiple 2 P)=2^(2^d-1))
    (q : Vertex d → ℕ) (hq : ¬generic q) (hc : connected q)
    (e : TwoPrimary (CriticalGroup q) ≃+ Multiple 2 P) :
    ∃ w : Vertex (d+1) → ℕ, generic w ∧ connected w ∧ primitive w ∧ w 0=0 ∧
      Nonempty (TwoPrimary (CriticalGroup w) ≃+ P) := by
  letI := critical_finite _ _ hc
  obtain ⟨k,hk⟩ := primary_uniform_exponent (A:=CriticalGroup q)
  obtain ⟨w,_,_,hwc,hwp,hw0,hwg,_,⟨E⟩⟩ := reverse_precision d k q hq
  letI := critical_finite _ _ hwc
  let f := (primary_reverse k hk (precision_group_equiv (k+1) E)).trans e
  have hW (p : TwoPrimary (CriticalGroup w)) : ∃ k : ℕ, (2^k:ℕ) • p=0 := by
    obtain ⟨k,hk⟩ := p.property
    exact ⟨k,Subtype.ext hk⟩
  have hC : Nat.card (ModMultiple 2 (TwoPrimary (CriticalGroup w)))=Nat.card (ModMultiple 2 P) := by
    rw [generic_binary_count d w hwg hwc,hcard]
  obtain ⟨iso⟩ := primary_type_unique hW hP f hC
  exact ⟨w,hwg,hwc,hwp,hw0,⟨iso⟩⟩

end TruthMines.Results.GenericCayleyOrderTwo
