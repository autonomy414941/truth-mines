module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.CompactCoinvariants
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.FlagOrbits

/-!
# Bruhat support filtration of the actual normalized principal series
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

section

open Matrix Set Topology Representation
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open Exhaustion FlagGeometry DoubleCells
open Genericity FlagOrbits SmoothAveraging


namespace Support

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
variable (α : Fin n → ℂˣ)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "U" => inversionUnipotent Fv (Fin.revPerm (n := n))
local notation "X" => Flag n Fv
local notation "Gv" => FinitePlaceGL n v
local notation "Bv" => upperBorel (F := Fv) n
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "Vπ" => UnramifiedPrincipalSeriesSpace v α
local notation "χ" => normalizedUnramifiedCharacter v α

def value (g : Gv) : Vπ →ₗ[ℂ] ℂ where
  toFun f := f.val.val g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem value_borel_mul (f : Vπ) (b : Bv) (g : Gv) :
    value v α (b.val * g) f = (χ b : ℂ) * value v α g f :=
  f.val.property b g

theorem value_ne_zero_iff_leftFlag_eq (f : Vπ) {g h : Gv} (hgh : leftFlag g = leftFlag h) :
    value v α g f ≠ 0 ↔ value v α h f ≠ 0 := by
  let b : Bv := ⟨g * h⁻¹,leftFlag_eq.mp hgh⟩
  have hmul : b.val * h = g := by simp [b,mul_assoc]
  rw [← hmul,value_borel_mul,mul_ne_zero_iff]
  exact ⟨fun h => h.2,fun h => ⟨(χ b).ne_zero,h⟩⟩

def flagSupport (f : Vπ) : Set X := leftFlag '' {g : Gv | value v α g f ≠ 0}

@[simp] theorem leftFlag_mem_flagSupport (f : Vπ) (g : Gv) :
    leftFlag g ∈ flagSupport v α f ↔ value v α g f ≠ 0 := by
  constructor
  · rintro ⟨h,hh,he⟩
    exact (value_ne_zero_iff_leftFlag_eq v α f he).mp hh
  · intro hg
    exact ⟨g,hg,rfl⟩

theorem flagSupport_isClosed (f : Vπ) : IsClosed (flagSupport v α f) := by
  apply leftFlag_isOpenQuotientMap.isQuotientMap.isCoinducing.isClosed_preimage.mp
  have he : leftFlag ⁻¹' flagSupport v α f = {g : Gv | value v α g f = 0}ᶜ := by
    ext g
    simp only [mem_preimage,leftFlag_mem_flagSupport,mem_compl_iff,mem_ofPred_eq,ne_eq]
  rw [he]
  exact (f.property.isClopen_fiber 0).2.isClosed_compl

theorem flagSupport_isCompact (f : Vπ) : IsCompact (flagSupport v α f) :=
  (flagSupport_isClosed v α f).isCompact

/-- Actual subspace with support in a collection of flag cosets. -/
def supportedSpace (S : Set X) : Submodule ℂ Vπ where
  carrier := {f | ∀ g : Gv, leftFlag g ∉ S → value v α g f = 0}
  zero_mem' g _ := map_zero _
  add_mem' {f h} hf hh g hg := by rw [map_add,hf g hg,hh g hg,zero_add]
  smul_mem' c f hf g hg := by rw [map_smul,hf g hg,smul_zero]

theorem mem_supportedSpace_iff (S : Set X) (f : Vπ) :
    f ∈ supportedSpace v α S ↔ flagSupport v α f ⊆ S := by
  constructor
  · intro h q hq
    obtain ⟨g,rfl⟩ := leftFlag_surjective q
    exact by_contra (fun hg => (leftFlag_mem_flagSupport v α f g).mp hq (h g hg))
  · intro h g hg
    exact not_not.mp fun he => hg (h ((leftFlag_mem_flagSupport v α f g).mpr he))

def twistedSeries (ψ' : U →* ℂˣ) : Representation ℂ U Vπ := by
  let τ : Representation ℂ U Vπ := MonoidHom.comp (unramifiedPrincipalSeries v α)
    (inversionUnipotent Fv (Fin.revPerm (n := n))).subtype
  exact inverseCharacterTwist (G := U) (V := Vπ) ψ' τ

theorem twistedSeries_smooth (ψ : U →* ℂˣ) (hψ : IsOpen (ψ.ker : Set U)) :
    IsSmooth (G := U) (V := Vπ) (twistedSeries v α ψ) :=
  isSmooth_inverseCharacterTwist (G := U) (V := Vπ) ψ _ hψ
    (fun f => (unramifiedPrincipalSeries_isSmooth v α f).preimage continuous_subtype_val)

theorem twistedSeries_apply (ψ : U →* ℂˣ) (u : U) (f : Vπ) :
    twistedSeries v α ψ u f =
      ((ψ u)⁻¹ : ℂˣ).val • unramifiedPrincipalSeries v α u.val f := rfl

theorem twistedSeries_value (ψ : U →* ℂˣ) (u : U) (g : Gv) (f : Vπ) :
    value v α g (twistedSeries v α ψ u f) =
      (((ψ u)⁻¹ : ℂˣ) : ℂ) * value v α (g * u.val) f := rfl

theorem supportedSpace_stable (ψ : U →* ℂˣ) (S : Set X)
    (hS : ∀ (u : U) (q : X), q ∈ S → u • q ∈ S) (u : U) {f : Vπ}
    (hf : f ∈ supportedSpace v α S) :
    twistedSeries v α ψ u f ∈ supportedSpace v α S := by
  intro g hg
  have hnot : leftFlag (g * u.val) ∉ S := by
    intro h
    apply hg
    have he := hS u _ h
    rwa [upperUnipotent_smul_leftFlag,mul_assoc,mul_inv_cancel,mul_one] at he
  rw [twistedSeries_value,hf _ hnot,mul_zero]

/-- The normalized inducing character is trivial on the unipotent
fiber stabilizer in every genuine Weyl cell. -/
theorem normalizedChar_conj_of_mem (w : Equiv.Perm (Fin n)) (u : U)
    (h : Gn.perm Fv w * u.val * (Gn.perm Fv w)⁻¹ ∈ Bv) :
    χ ⟨_,h⟩ = 1 := by
  let b : Bv := ⟨_,h⟩
  have hu : u.val ∈ Gn.N n Fv := by
    rw [← longestInversion_eq_upperUnipotent (F := Fv)]
    exact u.prop
  have hd (i : Fin n) : upperBorelDiagonal n b i = 1 := by
    apply Units.ext
    rw [upperBorelDiagonal_val]
    change (Gn.perm Fv w * u.val * (Gn.perm Fv w)⁻¹).val i i = 1
    calc
      _ = u.val.val (w.symm i) (w.symm i) := Gn.perm_mul_mul_inv w u.val i i
      _ = 1 := by rw [(Gn.mem_N u.val).mp hu le_rfl,Matrix.one_apply_eq]
  change χ b = 1
  simp [normalizedUnramifiedCharacter,unramifiedBorelCharacter,borelHalfModulus,hd]

theorem fixed_at_weyl_zero_of_stabilizer (ψ : U →* ℂˣ) (w : Equiv.Perm (Fin n)) (u : U) (f : Vπ)
    (hfix : twistedSeries v α ψ u f = f)
    (hne : ψ u ≠ 1)
    (h : Gn.perm Fv w * u.val * (Gn.perm Fv w)⁻¹ ∈ Bv) :
    value v α (Gn.perm Fv w) f = 0 := by
  let b : Bv := ⟨_,h⟩
  have he := congrArg (value v α (Gn.perm Fv w)) hfix
  rw [twistedSeries_value] at he
  have hmul : Gn.perm Fv w * u.val = b.val * Gn.perm Fv w := by simp [b,mul_assoc]
  rw [hmul,value_borel_mul,normalizedChar_conj_of_mem v α w u h,Units.val_one,one_mul] at he
  by_contra hz
  have hunit : (ψ u)⁻¹ = 1 :=
    Units.ext (mul_right_cancel₀ hz (he.trans (one_mul _).symm))
  exact hne (inv_eq_one.mp hunit)

end Support

end

section

open Matrix Set Topology Representation
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open Exhaustion FlagGeometry DoubleCells RankCounts
open Genericity FlagOrbits SmoothAveraging Support


namespace SupportFiltration

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
variable (α : Fin n → ℂˣ)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "U" => inversionUnipotent Fv (Fin.revPerm (n := n))
local notation "X" => Flag n Fv
local notation "Gv" => FinitePlaceGL n v
local notation "Vπ" => UnramifiedPrincipalSeriesSpace v α
local notation "P" => Fin (n+1) × Fin (n+1)
local notation "W" => Equiv.Perm (Fin n)
local notation "L" => Fin.revPerm (n := n)

def permutationScore (w : W) : ℕ :=
  ∑ i : P, southwestPermCount w i.1.val i.2.val

theorem flagScore_of_mem_cell (w : W) {q : X} (h : q ∈ flagCell w) :
    flagScore q = permutationScore w := by
  exact Finset.sum_congr rfl (fun a _ => h a)

theorem flagScore_smul (u : U) (q : X) : flagScore (u • q) = flagScore q := by
  obtain ⟨w,hw⟩ := flagCell_cover q
  rw [flagScore_of_mem_cell v w (smul_mem_flagCell w u hw),flagScore_of_mem_cell v w hw]

def scoreAtLeast (r : ℕ) : Set X := {q | r ≤ flagScore q}

theorem compact_support_inter_cell (r : ℕ) {S : Set X} (hS : IsCompact S)
    (hf : S ⊆ scoreAtLeast v r) (w : W) (hw : permutationScore w = r) :
    IsCompact ((Subtype.val : ↥(flagCell (F := Fv) w) → X) ⁻¹' S) := by
  rw [Subtype.isCompact_iff,Set.image_preimage_eq_inter_range,Subtype.range_coe]
  let D : Set X := ⋂ a : P, {q | flagRank q a.1.val a.2.val ≤ southwestPermCount w a.1.val a.2.val}
  have hD : IsClosed D := by
    apply isClosed_iInter
    intro a
    rw [← isOpen_compl_iff]
    have he : ({q : X | flagRank q a.1.val a.2.val ≤ southwestPermCount w a.1.val a.2.val} : Set X)ᶜ =
        {q | southwestPermCount w a.1.val a.2.val + 1 ≤ flagRank q a.1.val a.2.val} := by
      ext q; simp
    rw [he]; exact flagRank_open_superlevel _ _ _
  have he : S ∩ flagCell (F := Fv) w = S ∩ D := by
    ext q
    constructor
    · rintro ⟨hs,hc⟩
      exact ⟨hs,Set.mem_iInter.mpr fun a => (hc a).le⟩
    · rintro ⟨hs,hb⟩
      refine ⟨hs,fun a => le_antisymm (Set.mem_iInter.mp hb a) ?_⟩
      by_contra hne
      have hlt : flagScore q < permutationScore w :=
        Finset.sum_lt_sum (fun b _ => Set.mem_iInter.mp hb b)
          ⟨a,Finset.mem_univ _,lt_of_not_ge hne⟩
      exact (not_lt_of_ge (hf hs)) (hw ▸ hlt)
  rw [he]
  exact hS.inter_right hD


theorem flagSupport_inter_cell_isCompact (r : ℕ) (f : Vπ)
    (hf : flagSupport v α f ⊆ scoreAtLeast v r) (w : W)
    (hw : permutationScore w = r) :
    IsCompact ((Subtype.val : ↥(flagCell (F := Fv) w) → X) ⁻¹' flagSupport v α f) :=
  compact_support_inter_cell v r (flagSupport_isCompact v α f) hf w hw


private theorem eval_zero_of_span_translates (ψ : U →* ℂˣ) (J : Subgroup U) (f z : Vπ)
    (hz : z ∈ Submodule.span ℂ (Set.range fun u : J => (twistedSeries v α ψ) u.val f)) (g : Gv)
    (hf : ∀ u : J, value v α (g * (u.val : U).val) (f) = 0) :
    value v α (g) (z) = 0 := by
  have hker : Submodule.span ℂ (Set.range fun u : J => (twistedSeries v α ψ) u.val f) ≤
      LinearMap.ker (value v α g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    change value v α (g) ((twistedSeries v α ψ) u.val f) = 0
    rw [twistedSeries_value,hf u,mul_zero]
  exact hker hz

/-- One level works for every vector whose flag support is contained in
the same compact set at the indicated rank. -/
theorem exists_level_covering_compact_support (ψ : U →* ℂˣ) (hψ : SmoothGeneric ψ)
    (r : ℕ) (hr : r < reverseScore n) {S : Set X} (hS : IsCompact S)
    (hf : S ⊆ scoreAtLeast v r) :
    ∃ M : ℕ, ∀ w : W, permutationScore w = r →
      (∀ q : ↥(flagCell (F := Fv) w), q.val ∈ S →
        ∃ u : U, u ∈ unipotentLevel v M ∧ u • cellBase (F := Fv) w = q) ∧
      ∃ u : U, u ∈ unipotentLevel v M ∧ ψ u ≠ 1 ∧
        Gn.perm Fv w * u.val * (Gn.perm Fv w)⁻¹ ∈ upperBorel (F := Fv) n := by
  classical
  let coverCell (w : W) (m : ℕ) : Prop :=
    (∀ q : ↥(flagCell (F := Fv) w), q.val ∈ S →
      ∃ u : U, u ∈ unipotentLevel v m ∧ u • cellBase (F := Fv) w = q) ∧
    ∃ u : U, u ∈ unipotentLevel v m ∧ ψ u ≠ 1 ∧
      Gn.perm Fv w * u.val * (Gn.perm Fv w)⁻¹ ∈ upperBorel (F := Fv) n
  have hcover (w : W) : ∃ m, permutationScore w = r → coverCell w m := by
    by_cases hw : permutationScore w = r
    · have hne : w ≠ L := by
        intro he
        subst w
        exact (ne_of_gt hr) hw
      obtain ⟨i,hi⟩ := exists_stage_of_compactCell v w
        (compact_support_inter_cell v r hS hf w hw)
      obtain ⟨u,hu,huc⟩ := exists_generic_stabilizer_nonlongest ψ hψ w hne
      obtain ⟨j,hj⟩ := (eventually_mem_unipotentLevel v u).exists
      exact ⟨max i j,fun _ => ⟨fun q hq => by
        obtain ⟨t,ht,he⟩ := hi q hq
        exact ⟨t,unipotentLevel_monotone v (le_max_left i j) ht,he⟩,
        u,unipotentLevel_monotone v (le_max_right i j) hj,hu,huc⟩⟩
    · exact ⟨0,fun he => (hw he).elim⟩
  choose m hm using hcover
  let M := Finset.univ.sup m
  have hM (w : W) : m w ≤ M := Finset.le_sup (Finset.mem_univ w)
  refine ⟨M,fun w hw => ?_⟩
  obtain ⟨hc,u,hu,hn,hconj⟩ := hm w hw
  refine ⟨fun q hq => ?_,u,unipotentLevel_monotone v (hM w) hu,hn,hconj⟩
  obtain ⟨t,ht,he⟩ := hc q hq
  exact ⟨t,unipotentLevel_monotone v (hM w) ht,he⟩

/-- The fixed average raises flag support uniformly for every vector
in the same compact support bound and at the same chosen level. -/
theorem higher_support_of_fixed_span (ψ : U →* ℂˣ)
    (r M : ℕ) {S : Set X} (hS : S ⊆ scoreAtLeast v r)
    (hCover : ∀ w : W, permutationScore w = r →
      (∀ q : ↥(flagCell (F := Fv) w), q.val ∈ S →
        ∃ u : U, u ∈ unipotentLevel v M ∧ u • cellBase (F := Fv) w = q) ∧
      ∃ u : U, u ∈ unipotentLevel v M ∧ ψ u ≠ 1 ∧
        Gn.perm Fv w * u.val * (Gn.perm Fv w)⁻¹ ∈ upperBorel (F := Fv) n)
    (f z : Vπ) (hf : flagSupport v α f ⊆ S)
    (hspan : z ∈ Submodule.span ℂ (Set.range fun u : (unipotentLevel v M).toSubgroup =>
      (twistedSeries v α ψ) u.val f))
    (hfix : ∀ u : (unipotentLevel v M).toSubgroup, (twistedSeries v α ψ) u.val z = z) :
    flagSupport v α z ⊆ scoreAtLeast v (r+1) := by
  let J : Subgroup U := (unipotentLevel v M).toSubgroup
  intro q hq
  obtain ⟨g,rfl⟩ := leftFlag_surjective q
  have hz : value v α (g) (z) ≠ 0 := (leftFlag_mem_flagSupport v α z g).mp hq
  have hin : r ≤ flagScore (leftFlag g) := by
    by_contra hfalse
    apply hz
    apply eval_zero_of_span_translates v α ψ J f z hspan g
    intro t
    by_contra hn
    have hge := hS (hf ((leftFlag_mem_flagSupport v α f _).mpr hn))
    have hqeq : leftFlag (g * (t.val : U).val) = (t.val : U)⁻¹ • leftFlag g := by
      rw [upperUnipotent_smul_leftFlag,Subgroup.coe_inv,inv_inv]
    change r ≤ flagScore (leftFlag (g * (t.val : U).val)) at hge
    rw [hqeq,flagScore_smul v] at hge
    exact hfalse hge
  change r+1 ≤ flagScore (leftFlag g)
  by_contra hfalse
  have heq : flagScore (leftFlag g) = r := by omega
  obtain ⟨w,hw⟩ := flagCell_cover (leftFlag g)
  have hs : permutationScore w = r := (flagScore_of_mem_cell v w hw).symm.trans heq
  obtain ⟨hcell,u,huM,hne,hconj⟩ := hCover w hs
  let q : ↥(flagCell (F := Fv) w) := ⟨leftFlag g,hw⟩
  have hqJ : ∃ t : J, t.val • cellBase (F := Fv) w = q := by
    by_contra hnot
    apply hz
    apply eval_zero_of_span_translates v α ψ J f z hspan g
    intro a
    by_contra hne'
    have hqeq : leftFlag (g * (a.val : U).val) = (a.val : U)⁻¹ • leftFlag g := by
      rw [upperUnipotent_smul_leftFlag,Subgroup.coe_inv,inv_inv]
    have hw' : leftFlag (g * (a.val : U).val) ∈ flagCell (F := Fv) w := by
      rw [hqeq]
      exact smul_mem_flagCell w _ hw
    let q' : ↥(flagCell (F := Fv) w) := ⟨_,hw'⟩
    obtain ⟨b,hb,hab⟩ := hcell q' (hf ((leftFlag_mem_flagSupport v α f _).mpr hne'))
    let b' : J := ⟨b,hb⟩
    have hqq : (a.val : U)⁻¹ • q = q' := Subtype.ext hqeq.symm
    apply hnot
    refine ⟨a*b',?_⟩
    change ((a.val : U) * b) • cellBase (F := Fv) w = q
    rw [mul_smul,hab,← hqq,smul_smul,mul_inv_cancel,one_smul]
  obtain ⟨t,ht⟩ := hqJ
  have hfbase : value v α (Gn.perm Fv w) (z) = 0 :=
    fixed_at_weyl_zero_of_stabilizer v α ψ w u z (hfix ⟨u,huM⟩) hne hconj
  have htranslate := congrArg (value v α (Gn.perm Fv w)) (hfix t⁻¹)
  rw [twistedSeries_value,hfbase] at htranslate
  have hout : value v α (Gn.perm Fv w * (t.val : U).val⁻¹) (z) = 0 := by
    exact (mul_eq_zero.mp htranslate).resolve_left (((ψ ((t⁻¹ : J).val))⁻¹ : ℂˣ).ne_zero)
  have hflag : leftFlag (Gn.perm Fv w * (t.val : U).val⁻¹) = leftFlag g := by
    have hh := congrArg Subtype.val ht
    change (t.val : U) • leftFlag (Gn.perm Fv w) = leftFlag g at hh
    rw [upperUnipotent_smul_leftFlag] at hh
    exact hh
  exact (value_ne_zero_iff_leftFlag_eq v α z hflag).mpr hz hout

/-- One complete rank-filtration step. The resulting vector has the
same genuine twisted coinvariant class, with every cell at the old level
removed in one compact average. -/
theorem exists_higher_supported (ψ : U →* ℂˣ) (hψ : SmoothGeneric ψ) (r : ℕ) (hr : r < reverseScore n)
    (f : Vπ) (hf : flagSupport v α f ⊆ scoreAtLeast v r) :
    ∃ z : Vπ, Coinvariants.mk (twistedSeries v α ψ) z = Coinvariants.mk (twistedSeries v α ψ) f ∧
      flagSupport v α z ⊆ scoreAtLeast v (r+1) := by
  classical
  obtain ⟨M,hCover⟩ := exists_level_covering_compact_support v ψ hψ r hr
    (flagSupport_isCompact v α f) hf
  let J : Subgroup U := (unipotentLevel v M).toSubgroup
  obtain ⟨z,hspan,hmk,hfix⟩ := exists_compact_average (G := U) (V := Vπ) (twistedSeries v α ψ) (twistedSeries_smooth v α ψ hψ.1) J
    (unipotentLevel_isCompact v M) f
  exact ⟨z,hmk,higher_support_of_fixed_span v α ψ r M hf hCover f z (Subset.rfl) hspan hfix⟩

/-- Every twisted coinvariant class has a representative supported in the
actual open Bruhat cell. -/
theorem exists_openCell_representative (ψ : U →* ℂˣ) (hψ : SmoothGeneric ψ) (f : Vπ) :
    ∃ z : Vπ, Coinvariants.mk (twistedSeries v α ψ) z = Coinvariants.mk (twistedSeries v α ψ) f ∧
      flagSupport v α z ⊆ flagCell (F := Fv) L := by
  have h (r : ℕ) (hr : r ≤ reverseScore n) : ∃ z : Vπ,
      Coinvariants.mk (twistedSeries v α ψ) z = Coinvariants.mk (twistedSeries v α ψ) f ∧ flagSupport v α z ⊆ scoreAtLeast v r := by
    induction r with
    | zero => exact ⟨f,rfl,fun q _ => Nat.zero_le (flagScore q)⟩
    | succ r IH =>
      obtain ⟨z,hz,hzs⟩ := IH (by omega)
      obtain ⟨y,hy,hys⟩ := exists_higher_supported v α ψ hψ r (by omega) z hzs
      exact ⟨y,hy.trans hz,hys⟩
  obtain ⟨z,hz,hs⟩ := h (reverseScore n) le_rfl
  exact ⟨z,hz,fun q hq => (flagScore_eq_reverseScore_iff q).mp
    (le_antisymm (flagScore_le_reverseScore q) (hs hq))⟩

end SupportFiltration

end

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
