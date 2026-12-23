import CasselsSimultaneousCyclotomicCharacterScratch
import CasselsCyclicClassNormCharacterScratch
import CasselsUnramifiedFrobeniusGeneratorScratch
import CasselsUnramifiedTowersScratch
import TruthMines.Core.NumberTheory.Arith.Cyclo.Auxiliary
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory

set_option autoImplicit false
noncomputable section

namespace CasselsSimultaneousGlobalSplittingScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Transcendence
open CasselsCyclicClassNormCharacterScratch CasselsSimultaneousCyclotomicCharacterScratch
open CasselsUnramifiedResidueLiftsScratch CasselsUnramifiedTowersScratch CasselsUnramifiedFrobeniusGeneratorScratch
open scoped Classical

structure FrobPoint where
  p : Nat.Primes
  embedding : letI : Fact p.val.Prime := ⟨p.prop⟩; qbar →+* Qpbar p.val

variable {K : IntermediateField ℚ ℂ} [NumberField K]

abbrev FrobPoint.card (K : IntermediateField ℚ ℂ) [NumberField K] (u : FrobPoint) : ℕ :=
  letI : Fact u.p.val.Prime := ⟨u.p.prop⟩
  resCard K u.embedding

abbrev FrobPoint.residueDegree {L : IntermediateField ℚ ℂ} (h : K ≤ L) (u : FrobPoint)
    [NumberField L] : ℕ :=
  letI : Fact u.p.val.Prime := ⟨u.p.prop⟩
  (finPlace L u.embedding).relF (inc h)

/-- The arithmetic Frobenius order divides the actual residue
degree of the cyclic cut-out. This uses the existing completion
norm formula, not a new formal local reciprocity axiom. -/
theorem frob_order_dvd_norm_residueDegree (χ : GalChar K) {p : ℕ} [Fact p.Prime]
    (ι : qbar →+* Qpbar p) (hm : FrobMatch χ χ.hecke ι)
    {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) :
    orderOf (χ g) ∣ (finPlace χ.H ι).relF (inc χ.le_H) := by
  let v := finPlace K ι
  let w := finPlace χ.H ι
  let d := w.relF (inc χ.le_H)
  let h : (Place.fin w).comap (algebraMap K χ.H) = Place.fin v :=
    FinPlace.over (comap_finPlace ι χ.le_H)
  let x := Place.normMap h w.uniformizer
  have hx : v.ord x = d := by
    rw [FinPlace.ord_normMap,FinPlace.ord_uniformizer,mul_one]
    rfl
  have he : χ g = χ.hecke.euler v :=
    (hm g hg v.uniformizer v.ord_uniformizer).trans (hm.unramified.euler_eq.symm)
  have hNorm : χ.hecke.component (Place.fin v) x = 1 := local_matched_character_of_norm χ h _
  rw [hm.unramified.component_eq,hx,← he,zpow_natCast] at hNorm
  exact orderOf_dvd_of_pow_eq_one hNorm

/-- Oddness of the cyclotomic character forces every upper place
above a real place in the cut-out extension to be complex. -/
theorem odd_cyclotomic_cutout_complex {m : ℕ} [NeZero m] (φ : (ZMod m)ˣ →* qbar) (hφ : φ (-1) ≠ 1) :
    let χ := Descent.cycChar K φ
    ∀ (v : NumberField.InfinitePlace K) (w : NumberField.InfinitePlace χ.H),
      (Place.inf w).comap (algebraMap K χ.H) = Place.inf v → v.IsReal → w.IsComplex := by
  intro χ v w h hv
  obtain ⟨g,hg⟩ := archEmb_surjective χ.H w.embedding
  have hArch : (archEmb χ.H g).comp (algebraMap K χ.H) = archEmb K g :=
    RingHom.ext (fun _ => rfl)
  have hvMk : NumberField.InfinitePlace.mk (archEmb K g) = v := by
    apply Place.inf.inj
    rw [← h,Place.comap_inf,← NumberField.InfinitePlace.mk_embedding w,← hg,NumberField.InfinitePlace.comap_mk,hArch]
  have ha : archConj g ∈ GK K := (archConj_mem_GK_iff K g).2
    ((NumberField.InfinitePlace.isReal_mk_iff).1 (hvMk.symm ▸ hv))
  apply NumberField.InfinitePlace.not_isReal_iff_isComplex.1
  intro hR
  have h₂ : archConj g ∈ GK χ.H := by
    rw [archConj_mem_GK_iff χ.H,hg,← NumberField.InfinitePlace.isReal_iff]
    exact hR
  have h₃ : (⟨archConj g,ha⟩ : GK K) ∈ χ.ker := by
    rw [← χ.GKrel_H]
    exact h₂
  have h₄ : χ ⟨archConj g,ha⟩ = 1 := (Char.mem_ker χ).1 h₃
  change Descent.cycChar K φ (⟨archConj g,ha⟩ : GK K) = 1 at h₄
  rw [Descent.cycChar_apply,modCyc_archConj] at h₄
  exact hφ h₄

/-- One actual cyclic number-field extension simultaneously supplies
the specified prime-power factors of the actual residue degrees and
splits all real places. -/
theorem exists_global_cutout_with_residue_orders (I : Type) [Fintype I]
    (u : I → FrobPoint) (ℓ a : I → ℕ) (hℓ : ∀ i, (ℓ i).Prime) :
    ∃ χ : GalChar K,
      (∀ i, ℓ i ^ a i ∣ (u i).residueDegree χ.le_H) ∧
      (∀ (v : NumberField.InfinitePlace K) (w : NumberField.InfinitePlace χ.H),
        (Place.inf w).comap (algebraMap K χ.H) = Place.inf v → v.IsReal → w.IsComplex) := by
  let q (i : I) := (u i).card K
  let B := max 2 (Finset.univ.sup q)
  have hq (i : I) : 1 < q i := by
    letI : Fact (u i).p.val.Prime := ⟨(u i).p.prop⟩
    exact one_lt_resCard K (u i).embedding
  have hqB (i : I) : q i ≤ B :=
    (Finset.le_sup (f := q) (Finset.mem_univ i)).trans (le_max_right _ _)
  obtain ⟨m,hm,hAvoid,φ,hφ,hord⟩ :=
    exists_simultaneous_odd_character I q ℓ a B (le_max_left _ _) hq hqB hℓ
  letI : NeZero m := ⟨by omega⟩
  letI : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  letI : CycloAux := CycloAux.assemblyStep
  letI : Full := TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  let χ := Descent.cycChar K φ
  obtain ⟨ψ,hmatch,hF,_⟩ := Descent.exists_cycChar K φ
  have he : ψ = χ.hecke := hmatch.eq_right χ.match_hecke
  rw [he] at hF
  refine ⟨χ,?_,odd_cyclotomic_cutout_complex φ hφ⟩
  intro i
  let p := (u i).p
  letI : Fact p.val.Prime := ⟨p.prop⟩
  let ι := (u i).embedding
  have hpq : p.val ∣ q i := p_dvd_resCard K ι
  have hpB : p.val ≤ B :=
    (Nat.le_of_dvd (Nat.zero_lt_one.trans (hq i)) hpq).trans (hqB i)
  have hm' : ¬ p.val ∣ m := hAvoid p.val p.prop hpB
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  obtain ⟨z,hz,hd⟩ := hord i
  have hFrob : modCyc m (g : GQ) = z := by
    apply Units.ext
    rw [hz]
    simpa only [Subgroup.coe_inv,inv_inv,q,FrobPoint.card] using hg.modCyc_inv (n := m) hm'
  have hd' : ℓ i ^ a i ∣ orderOf (χ g) := by
    change ℓ i ^ a i ∣ orderOf (Descent.cycChar K φ g)
    rw [Descent.cycChar_apply,hFrob]
    exact hd
  exact hd'.trans (frob_order_dvd_norm_residueDegree χ ι (hF p.val hm' ι) hg)

/-- The residue lift of any subfield of the residue image lies in
the actual local field. No assumption of unramifiedness of the
upper field is needed. -/
theorem residueLift_le_of_le_residueImage {p : ℕ} [Fact p.Prime]
    (L : QStage p) (R : RStage p) (h : R ≤ residueImage L) :
    residueLift p R ≤ L := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup L]
  apply IntermediateField.fixedField_le
  intro g hg
  change residueAction p g ∈ R.fixingSubgroup
  apply IntermediateField.fixingSubgroup_antitone h
  rw [← map_fixingSubgroup_residueAction]
  exact ⟨g,hg,rfl⟩

private theorem chart_sup_le_of_rank_dvd {p : ℕ} [Fact p.Prime]
    (F E : QStage p) [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E]
    [Finite (res ℚ_[p])] [Finite (res E)] (hFE : F ≤ E)
    (n m : ℕ) [NeZero n] (hd : n ∣ m)
    (hRank : Module.finrank (res ℚ_[p]) (res E) = Module.finrank (res ℚ_[p]) (res F) * m) :
    F ⊔ residueLift p (residueStageFor p F n) ≤ E := by
  let R := residueStageFor p F n
  letI : Finite (residueImage E) := Finite.of_injective (residueImageEquiv E).symm
    (residueImageEquiv E).symm.injective
  have hR : R ≤ residueImage E := by
    apply residueStage_le_of_finrank_dvd
    rw [residueStageFor_finrank,finrank_residueImage,hRank]
    exact Nat.mul_dvd_mul_left _ hd
  exact sup_le hFE (residueLift_le_of_le_residueImage E R hR)

/-- Divisibility of the actual residue degree means that the
canonical unramified chart of that degree is contained in the
actual upper local field. -/
theorem unramifiedChart_le_of_residueDegree_dvd
    {L : IntermediateField ℚ ℂ} [NumberField L] (h : K ≤ L) (u : FrobPoint)
    (n : ℕ) [NeZero n] (hd : n ∣ u.residueDegree h) :
    letI : Fact u.p.val.Prime := ⟨u.p.prop⟩
    localField K u.embedding ⊔ residueLift u.p.val
        (residueStageFor u.p.val (localField K u.embedding) n) ≤ localField L u.embedding := by
  let p := u.p.val
  letI : Fact p.Prime := ⟨u.p.prop⟩
  let ι := u.embedding
  let F := localField K ι
  let E := localField L ι
  letI : Finite (res ℚ_[p]) := Nat.finite_of_card_ne_zero
    ((card_res_qp p).trans_ne u.p.prop.ne_zero)
  letI : Finite (res E) := Module.finite_of_finite (res ℚ_[p])
  have hRank : Module.finrank (res ℚ_[p]) (res E) =
      Module.finrank (res ℚ_[p]) (res F) * u.residueDegree h :=
    calc
      _ = resDeg L ι := (resDeg_eq_finrank L ι).symm
      _ = (finPlace L ι).f := resDeg_eq_f L ι
      _ = (finPlace K ι).f * u.residueDegree h := FinPlace.f_eq (comap_finPlace ι h)
      _ = resDeg K ι * u.residueDegree h :=
        congrArg (fun n : ℕ => n * u.residueDegree h) (resDeg_eq_f K ι).symm
      _ = _ := congrArg (fun n : ℕ => n * u.residueDegree h) (resDeg_eq_finrank K ι)
  exact chart_sup_le_of_rank_dvd F E (localField_monotone ι h) n _ hd hRank

/-- Simultaneously require any positive residue degree divisibility
at finitely many actual places. All real places become complex. -/
theorem exists_global_cutout_with_residue_degrees (I : Type) [Fintype I]
    (u : I → FrobPoint) (d : I → ℕ) (hd : ∀ i, d i ≠ 0) :
    ∃ χ : GalChar K,
      (∀ i, d i ∣ (u i).residueDegree χ.le_H) ∧
      (∀ (v : NumberField.InfinitePlace K) (w : NumberField.InfinitePlace χ.H),
        (Place.inf w).comap (algebraMap K χ.H) = Place.inf v → v.IsReal → w.IsComplex) := by
  let J := Σ i : I, {p : ℕ // p ∈ (d i).primeFactors}
  letI : Fintype J := inferInstanceAs (Fintype (Σ i : I, {p : ℕ // p ∈ (d i).primeFactors}))
  obtain ⟨χ,hχ,hArch⟩ := exists_global_cutout_with_residue_orders (K := K) J
    (fun j => u j.1) (fun j => j.2.val) (fun j => (d j.1).factorization j.2.val)
    (fun j => Nat.prime_of_mem_primeFactors j.2.prop)
  refine ⟨χ,fun i => ?_,hArch⟩
  let D := (u i).residueDegree χ.le_H
  have hD : D ≠ 0 := by
    letI : Fact (u i).p.val.Prime := ⟨(u i).p.prop⟩
    exact (FinPlace.relF_pos (inc χ.le_H) (finPlace χ.H (u i).embedding)).ne'
  change d i ∣ D
  apply (Nat.factorization_le_iff_dvd (hd i) hD).1
  intro p
  by_cases he : p ∈ (d i).primeFactors
  · exact ((Nat.prime_of_mem_primeFactors he).pow_dvd_iff_le_factorization hD).1
      (hχ ⟨i,p,he⟩)
  · have hz : (d i).factorization p = 0 := by
      by_contra hne
      exact he (by simpa only [Nat.support_factorization] using (Finsupp.mem_support_iff.2 hne))
    rw [hz]
    exact Nat.zero_le _

#print axioms exists_global_cutout_with_residue_degrees
#print axioms exists_global_cutout_with_residue_orders
#print axioms unramifiedChart_le_of_residueDegree_dvd

end CasselsSimultaneousGlobalSplittingScratch
