/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.EllipticTrace
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.EllipticNorm

/-! # Compact regular elliptic twisted centralizers on the actual adele group -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open NumberField Set Function _root_.MeasureTheory Topology
open scoped Classical Pointwise ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.InverseCoset
namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
variable (σ : Gal(E/F)) (n : ℕ) (hσ : Subgroup.zpowers σ = ⊤)
local notation "G" => normOneGL n E
local notation "B" => Matrix.GeneralLinearGroup (Fin n) E
local notation "ι" => rationalNormOneGL n E
local notation "Γ" => MonoidHom.range (rationalNormOneGL n E)
local notation "Q" => normOneAutomorphicQuotient n E
local notation "α" => galNormOne σ n
local notation "β" => glCoefficients n σ

/-- The actual ambient twisted centralizer restricted to the
determinant-module-one subgroup. -/
def ambientNormOneTwistedCentralizer (a : B) : Subgroup G :=
  (adelicTwistedCentralizer σ n (rationalGL n E a)).comap (normOneGL n E).subtype

local notation "C" => ambientNormOneTwistedCentralizer σ n
local notation "H" => normOneRationalTwistedCentralizer σ n
abbrev rationalInAmbientCentralizer (a : B) : Subgroup (C a) :=
  Subgroup.comap (Subgroup.subtype (C a)) (H a)
local notation "H'" => rationalInAmbientCentralizer σ n

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
theorem ambientNormOneTwistedCentralizer_closed (a : B) : IsClosed (C a : Set G) :=
  (adelicTwistedCentralizer_isClosed σ n (rationalGL n E a)).preimage continuous_subtype_val

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
theorem mem_ambientNormOneTwistedCentralizer_iff {a : B} {g : G} :
    g ∈ C a ↔ ι a * α g = g * ι a := by
  change g.val ∈ adelicTwistedCentralizer σ n (rationalGL n E a) ↔ _
  rw [mem_adelicTwistedCentralizer_iff]
  constructor
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg Subtype.val h

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
theorem rational_mem_ambientNormOneTwistedCentralizer_iff (a b : B) :
    ι b ∈ C a ↔ b ∈ twistedCentralizer σ n a :=
  rationalGL_mem_twistedCentralizer_iff a b

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
theorem rationalCentralizer_le_ambient (a : B) : H a ≤ C a := by
  rintro g ⟨b,hb,rfl⟩
  rw [rational_mem_ambientNormOneTwistedCentralizer_iff]
  rwa [rationalTwistedStabilizer_eq] at hb

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
theorem rationalAmbientCentralizer_eq (a : B) : H a = Γ ⊓ C a := by
  ext g
  constructor
  · intro hg
    exact ⟨(by obtain ⟨b,hb,rfl⟩ := hg; exact ⟨b,rfl⟩),rationalCentralizer_le_ambient σ n a hg⟩
  · rintro ⟨⟨b,rfl⟩,hb⟩
    refine ⟨b,?_,rfl⟩
    rw [rationalTwistedStabilizer_eq]
    exact (rational_mem_ambientNormOneTwistedCentralizer_iff σ n a b).mp hb

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
private theorem twistedPoint_centralizer (a : B) (g : C a) :
    g.val⁻¹ * ι a * α g.val = ι a := by
  rw [mul_assoc,(mem_ambientNormOneTwistedCentralizer_iff σ n).mp g.property,inv_mul_cancel_left]

theorem exists_compact_ambientCentralizerQuotient_research (hn : 0 < n)
    (a : B) (ha : regularEllipticNorm σ n hσ a)
    (hPres : ∀ g : G, (dxVec (Fin n) E).map (vectorEquiv n g.val) = dxVec (Fin n) E) :
    ∃ L : Set (C a), IsCompact L ∧ inverseCoset (H' a) '' L = univ := by
  obtain ⟨D,hD,hDs⟩ := regularElliptic_normOne_support_compact_research σ n hσ hn
    (isCompact_singleton (x:=ι a)) hPres
  obtain ⟨L,hL,hDL⟩ := exists_compact_lift_normOne (E:=E) n hD
  let f : G → ℝ := ({ι a} : Set G).indicator 1
  have hfs : Function.support f ⊆ {ι a} := fun x hx => by
    by_contra h
    exact hx (Set.indicator_of_notMem h _)
  obtain ⟨T,hT⟩ := regularEllipticTerm_finite_window σ n hσ hL
    (isCompact_singleton (x:=ι a)) hfs
  let R := T.filter (fun b => (cyclicTwistedSetoid σ n).r a b)
  have hchoose (b : R) : ∃ z : B, z⁻¹*a*β z = b.val :=
    (cyclicTwistedSetoid_iff σ n a b.val).mp ((Finset.mem_filter.mp b.property).2)
  choose z hz using hchoose
  let L0 : Set G := ⋃ b : R, (fun r : G => ι (z b)*r) '' L
  have hL0 : IsCompact L0 := isCompact_iUnion fun b : R => hL.image (continuous_const.mul continuous_id)
  let L1 : Set (C a) := Subtype.val ⁻¹' L0
  have hL1 : IsCompact L1 := (ambientNormOneTwistedCentralizer_closed σ n a).isClosedEmbedding_subtypeVal.isCompact_preimage hL0
  have hcover : inverseCoset (H' a) '' L1 = univ := by
    apply eq_univ_of_forall
    intro q
    obtain ⟨g,rfl⟩ := inverseCoset_surj (H' a) q
    obtain ⟨r,hr,he⟩ := hDL (hDs a ha g.val (by rw [twistedPoint_centralizer]; simp))
    obtain ⟨b,hb⟩ := (inverseCoset_eq_iff Γ r g.val).mp he
    obtain ⟨u,hu⟩ := b.property
    have hval : g.val = ι u*r := hb.trans (congrArg (·*r) hu.symm)
    have hterm : regularEllipticTerm σ n hσ f (u⁻¹*a*β u) r = 1 := by
      rw [← regularEllipticTerm_translate,← hval]
      simp [regularEllipticTerm,ha,twistedPoint_centralizer,f]
    have ht : u⁻¹*a*β u ∈ T := by
      by_contra hh
      exact one_ne_zero (hterm.symm.trans (hT r hr _ hh))
    let b' : R := ⟨u⁻¹*a*β u,Finset.mem_filter.mpr ⟨ht,(cyclicTwistedSetoid_iff σ n a _).mpr ⟨u,rfl⟩⟩⟩
    let s : B := u*(z b')⁻¹
    have hsu : s ∈ twistedCentralizer σ n a := by
      apply mem_twistedCentralizer_iff.mpr
      change a*β (u*(z b')⁻¹) = (u*(z b')⁻¹)*a
      have heq : u⁻¹*a*β u = (z b')⁻¹*a*β (z b') := (hz b').symm
      calc
        _ = u*(u⁻¹*a*β u)*(β (z b'))⁻¹ := by rw [map_mul,map_inv]; group
        _ = _ := by rw [heq]; group
    have hsH : ι s ∈ H a := ⟨s,(rationalTwistedStabilizer_eq σ n a).symm ▸ hsu,rfl⟩
    have hsC : ι s ∈ C a := rationalCentralizer_le_ambient σ n a hsH
    let r0 : G := ι (z b')*r
    have hr0 : r0 = (ι s)⁻¹*g.val := by
      rw [hval]
      change _ = (ι (u*(z b')⁻¹))⁻¹*(ι u*r)
      rw [map_mul,map_inv,_root_.mul_inv_rev,inv_inv]
      group
      rfl
    let r1 : C a := ⟨r0,hr0.symm ▸ (C a).mul_mem ((C a).inv_mem hsC) g.property⟩
    have hr1 : r1 ∈ L1 := mem_iUnion.mpr ⟨b',r,hr,rfl⟩
    let s1 : H' a := ⟨⟨ι s,hsC⟩,hsH⟩
    have heq : g = (s1 : C a)*r1 := Subtype.ext (by
      change g.val = ι s*r0
      rw [hr0,mul_inv_cancel_left])
    refine ⟨r1,hr1,?_⟩
    rw [heq,inverseCoset_subgroup_mul]
  exact ⟨L1,hL1,hcover⟩

theorem compact_ambientCentralizerQuotient_research (hn : 0 < n)
    (a : B) (ha : regularEllipticNorm σ n hσ a)
    (hPres : ∀ g : G, (dxVec (Fin n) E).map (vectorEquiv n g.val) = dxVec (Fin n) E) :
    CompactSpace ((C a) ⧸ H' a) := by
  obtain ⟨L,hL,hcover⟩ := exists_compact_ambientCentralizerQuotient_research σ n hσ hn a ha hPres
  exact ⟨hcover ▸ hL.image (continuous_inverseCoset (H' a))⟩


open Matrix Polynomial

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
private theorem ambientCentralizer_commutes_norm (a : B) (g : C a) :
    Commute g.val.val (rationalGL n E (cyclicNorm σ n a)) := by
  let r := rationalGL n E
  let T := adelicGalois n σ
  have hN : r (cyclicNorm σ n a) = twistedNorm T (orderOf σ) (r a) :=
    twistedNorm_map_intertwining r (glCoefficients n σ) T
      (fun b => (adelicGalois_rationalGL σ n b).symm) (orderOf σ) a
  have hT : T^orderOf σ = 1 := by rw [← map_pow,pow_orderOf_eq_one,map_one]
  have he : r a * T g.val.val = g.val.val * r a :=
    mem_adelicTwistedCentralizer_iff.mp g.property
  have htw : g.val.val⁻¹ * r a * T g.val.val = r a := by
    rw [mul_assoc,he,inv_mul_cancel_left]
  have h := orderedNorm_twisted_conjugate T g.val.val (r a) (orderOf σ)
  rw [htw,hT,MulAut.one_apply,← hN] at h
  change g.val.val * r (cyclicNorm σ n a) = r (cyclicNorm σ n a) * g.val.val
  calc
    _ = g.val.val * (g.val.val⁻¹ * r (cyclicNorm σ n a) * g.val.val) :=
      congrArg (g.val.val * ·) h
    _ = _ := by group

omit [NumberField F] in
/-- The actual ambient twisted centralizer of a regular elliptic norm
is commutative. The existing polynomial centralizer algebra is used
over the adelic scalar ring itself, not merely at separate places. -/
theorem ambientNormOneTwistedCentralizer_commutative (a : B)
    (ha : regularEllipticNorm σ n hσ a) (g h : C a) : g*h=h*g := by
  let u := rationalNormRepresentative σ hσ n a
  obtain ⟨b,hb⟩ := isConj_iff.mp (rationalNormRepresentative_spec σ hσ n a)
  let r := rationalGL n E
  let c := r b
  let N := r (cyclicNorm σ n a)
  let U := r (GeneralLinearGroup.map (algebraMap F E) u)
  have hU : c*N*c⁻¹ = U := by
    change r b * r (cyclicNorm σ n a) * (r b)⁻¹ = _
    rw [← map_inv,← map_mul,← map_mul,hb]
  have hcomm (x : C a) : Commute (c*x.val.val*c⁻¹) U := by
    rw [← hU]
    exact (ambientCentralizer_commutes_norm σ n a x).map (MulAut.conj c)
  let : Algebra F (Adele E) :=
    ((algebraMap E (Adele E)).comp (algebraMap F E)).toAlgebra
  have hUval : U.val = u.val.map (algebraMap F (Adele E)) := by
    ext i j
    rfl
  have hmatComm (x : C a) :
      Commute (c*x.val.val*c⁻¹).val (u.val.map (algebraMap F (Adele E))) := by
    rw [← hUval]
    exact (hcomm x).map (Units.coeHom _)
  have hRange := (EllipticCentralizer.extensionRep_injective_range
    (E:=Adele E) u.val ha).2
  have hgMem : (c*g.val.val*c⁻¹).val ∈ Set.range (EllipticCentralizer.extensionRep (Adele E) u.val) := by
    rw [hRange]
    exact hmatComm g
  have hhMem : (c*h.val.val*c⁻¹).val ∈ Set.range (EllipticCentralizer.extensionRep (Adele E) u.val) := by
    rw [hRange]
    exact hmatComm h
  obtain ⟨x,hx⟩ := hgMem
  obtain ⟨y,hy⟩ := hhMem
  have hc : Commute (c*g.val.val*c⁻¹) (c*h.val.val*c⁻¹) := by
    apply Units.ext
    change (c*g.val.val*c⁻¹).val * (c*h.val.val*c⁻¹).val =
      (c*h.val.val*c⁻¹).val * (c*g.val.val*c⁻¹).val
    rw [← hx,← hy,← map_mul,← map_mul,mul_comm]
  have hg' : Commute g.val.val h.val.val := by
    have h' := hc.map (MulAut.conj c⁻¹)
    simpa [MulAut.conj_apply,mul_assoc] using h'
  exact Subtype.ext (Subtype.ext hg'.eq)

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
