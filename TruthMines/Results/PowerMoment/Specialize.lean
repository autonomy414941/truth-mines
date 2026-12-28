module

public import TruthMines.Results.PowerMoment.Estimate

/-! # Failure of the fiber bound produces an ordinary finite configuration -/

@[expose] public section

open Finset Filter Real TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.SurfaceSieve Module KaehlerDifferential
  TruthMines.Core.NumberTheory.Transcendence.Fields
  TruthMines.Core.NumberTheory.Vojta.Unbounded
open scoped Classical
noncomputable section
namespace PowerMoment

variable {ℓ K j m d : ℕ} {β : Type} {r : Run ℓ K j}
  (b : β → Entry r) (x : Fin m → Sample r) (a : Sample r)

def packet (w : Fin m → J → L) (u : ℕ) : Packet ℓ K j β m where
  group := r.seq u
  b := fun t => (b t).1.pt u (b t).2
  x := fun i => (x i).pt u
  a := a.pt u
  w := fun i k => (w i k).rep u
  base := fun t => ((b t).1.rep u).box _
  mem := fun i => (x i).mem u
  anchor := a.mem u

lemma Run.cost :
    ∀ z : source (entry ∘ b) (Sample.val ∘ x) a.val, ∃ C, ∀ᶠ i in Ulim,
      height (z.val.rep i) ≤ C * Real.log (r.seq i).X := by
  let h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp r.grows)
  let S : Subfield L := Ultrafield.bddHeight h
  let T : IntermediateField ℚ L := S.toIntermediateField (fun q => by simp)
  have he (y : Sample r) (k) : y.val k ∈ S := by
    apply Ultrafield.mk_mem_bddHeight.mpr
    refine ⟨K,.of_forall fun i => ?_⟩
    have hh := int_height (z := (y.pt i k:ℤ)) (X := (r.seq i).X) (d := K)
      (le_trans (by decide) (r.seq i).pos) (by simpa using ((y.rep i).box k).2)
    simpa only [Int.cast_natCast, Function.comp_apply] using hh
  have ht : source (entry ∘ b) (Sample.val ∘ x) a.val ≤ T := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro z ((⟨t,rfl⟩|⟨⟨i,k⟩,rfl⟩)|⟨k,rfl⟩)
    · exact he (b t).1 (b t).2
    · exact he (x i) k
    · exact he a k
  exact fun z => Ultrafield.mem_bddHeight.mp (show z.val ∈ S from ht z.property)

lemma specialize [Fintype β] (hm : K*(Fintype.card β + 1)+3 ≤ m)
    (h : Frame d (entry ∘ b) (Sample.val ∘ x) a.val) : ∃ P : Packet ℓ K j β m, P.Good d := by
  let G := source (entry ∘ b) (Sample.val ∘ x) a.val
  let s := source.system h (ℓ := ℓ)
    ⟨lt_of_lt_of_le (by decide : 0 < 3) (r.seq 0).degree,fun i => (x i).common a⟩ (fun i => (x i).ne)
  let P := packet b x a fun i k => G.val (s.w i k)
  have ht : Tendsto (budget P) Ulim atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp r.grows)
  have hh : Represents s P G.val.toRingHom :=
    ⟨fun _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => Ultrafield.mk_rep _⟩
  let : Algebra.EssFiniteType ℚ G := source.finite
  obtain ⟨u,hu⟩ := (hh.good hm ht (Run.cost b x a)).exists
  exact ⟨P u,hu⟩

theorem bad_packet (hℓ : 3 ≤ ℓ) (h : ¬ PowerMoment.Few ℓ K j) :
    ∃ (β : Type) (_ : Fintype β) (m d : ℕ) (P : Packet ℓ K j β m), P.Good d := by
  obtain ⟨r⟩ := runs hℓ h
  obtain ⟨β,ht,m,d,b,x,a,hm,hf⟩ := r.choose
  exact ⟨β,ht,m,d,specialize b x a hm hf⟩

end PowerMoment
