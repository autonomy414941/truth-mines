import CasselsCyclicClassNormCharacterScratch
import CasselsArchRelativeBrauerInvariantScratch

set_option autoImplicit false
noncomputable section

namespace CasselsArchMatchedCharacterValueScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith.Place.Infinity
open NumberField
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable (χ : GalChar K)
variable {v : InfinitePlace K} {w : InfinitePlace χ.H}
variable (h : (Place.inf w).comap (algebraMap K χ.H) = Place.inf v)

include h in
/-- On real base places, the analytic parity is nontrivial exactly
when the genuine cyclic cutout complexifies the completion. -/
theorem matched_arch_parity (hv : v.IsReal) :
    χ.hecke.parity v = if w.IsComplex then -1 else 1 := by
  letI : Full := TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  obtain ⟨g,hg⟩ := archEmb_surjective χ.H w.embedding
  have hw : w = InfinitePlace.mk (archEmb χ.H g) :=
    w.mk_embedding.symm.trans (congrArg InfinitePlace.mk hg.symm)
  have hbase := h
  rw [hw,Place.comap_inf,InfinitePlace.comap_mk] at hbase
  have hv₀ : InfinitePlace.mk (archEmb K g) = v := Place.inf.inj hbase
  have hc : archConj g ∈ GK K :=
    (archConj_mem_GK_iff K g).2 (InfinitePlace.isReal_mk_iff.1 (hv₀.symm ▸ hv))
  let s : GK K := ⟨archConj g,hc⟩
  rw [← hv₀, χ.match_hecke.parity g hc]
  change χ s = _
  have hker : χ s = 1 ↔ w.IsReal := by
    rw [← Char.mem_ker,← χ.GKrel_H]
    change archConj g ∈ GK χ.H ↔ w.IsReal
    rw [archConj_mem_GK_iff χ.H g,hw,InfinitePlace.isReal_mk_iff]
  by_cases hwC : w.IsComplex
  · rw [if_pos hwC]
    have hn : χ s ≠ 1 :=
      fun h0 => (InfinitePlace.not_isReal_iff_isComplex.2 hwC) (hker.1 h0)
    have hs : s * s = 1 := Subtype.ext (archConj_mul_self g)
    have hsq : (χ s)^2 = 1 := by rw [pow_two,← map_mul,hs,map_one]
    have hm : (χ s - 1) * (χ s + 1) = 0 := by
      calc
        _ = (χ s)^2 - 1 := by ring
        _ = 0 := by rw [hsq,sub_self]
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 hm).resolve_left (sub_ne_zero.mpr hn))
  · rw [if_neg hwC]
    exact hker.2 (InfinitePlace.not_isComplex_iff_isReal.1 hwC)

include h in
/-- The matched archimedean local character is the usual sign for a
real-to-complex completion and is trivial otherwise. -/
theorem matched_arch_component (a : (Place.inf v).Completionˣ) :
    χ.hecke.component (Place.inf v) a =
      if w.IsComplex ∧ sign v a ≠ 1 then -1 else 1 := by
  rw [Hecke.component_inf]
  by_cases hsign : sign v a = 1
  · simp [hsign]
  have hv : v.IsReal := by
    by_contra h0
    exact hsign (sign_complex (InfinitePlace.not_isReal_iff_isComplex.1 h0) a)
  rw [if_neg hsign,matched_arch_parity χ h hv]
  simp [hsign]

#print axioms matched_arch_component

end CasselsArchMatchedCharacterValueScratch
