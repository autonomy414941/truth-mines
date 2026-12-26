module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.RepresentationTheory.Stabilizer
public import Mathlib.Tactic.Group
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import TruthMines.Core.NumberTheory.Automorphic.CompactInvariants.Exactness
public import TruthMines.Core.NumberTheory.Automorphic.PrincipalSeries
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.BruhatFlag
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicCompactTests

/-!
# Exactness of smooth induction from a closed subgroup

Casselman, *Introduction to the Theory of Admissible Representations of
p-adic Reductive Groups*, Proposition 2.4.4. We take the open-stabilizer
part of the existing locally constant Mathlib coinduction, so that no
compactness of the quotient is assumed.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic

open Representation Filter Topology
open scoped Topology

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V W U : Type uV} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {P : Subgroup G}
  {ρ : Representation ℂ P V} {σ : Representation ℂ P W} {τ : Representation ℂ P U}

/-- Postcomposition restricts Mathlib's coinduction map to locally constant vectors. -/
def locallyConstantCoindMap (f : ρ.IntertwiningMap σ) :
    (locallyConstantCoind P ρ).IntertwiningMap (locallyConstantCoind P σ) where
  toLinearMap := (Representation.coindMap P.subtype f).toLinearMap.restrict fun x hx => by
    change IsLocallyConstant (fun g => f (x.val g))
    exact (show IsLocallyConstant x.val from hx).comp f
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    funext h
    rfl

@[simp] theorem locallyConstantCoindMap_apply (f : ρ.IntertwiningMap σ)
    (x : locallyConstantCoindV P ρ) (g : G) :
    (locallyConstantCoindMap f x).val.val g = f (x.val.val g) := rfl

/-- The smooth vectors in the already-defined locally constant coinduction. -/
def smoothInductionV (P : Subgroup G) (ρ : Representation ℂ P V) :
    Submodule ℂ (locallyConstantCoindV P ρ) where
  carrier := {x | IsOpen ((Representation.stabilizer (locallyConstantCoind P ρ) x : Subgroup G) : Set G)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Representation.stabilizer_zero, Subgroup.coe_top, isOpen_univ]
  add_mem' {x y} hx hy := by
    exact Subgroup.isOpen_mono (Representation.le_stabilizer_add (locallyConstantCoind P ρ) x y)
      (hx.inter hy)
  smul_mem' a x hx := by
    exact Subgroup.isOpen_mono (Representation.le_stabilizer_smul (locallyConstantCoind P ρ) a x) hx

/-- The usual smooth induction model; the group acts by right translation. -/
def smoothInduction (P : Subgroup G) (ρ : Representation ℂ P V) :
    Representation ℂ G (smoothInductionV P ρ) :=
  (locallyConstantCoind P ρ).subrepresentation _ fun g x hx => by
    change IsOpen ((Representation.stabilizer (locallyConstantCoind P ρ)
      (locallyConstantCoind P ρ g x) : Subgroup G) : Set G)
    rw [Representation.stabilizer_conj]
    change IsOpen ((fun h : G => g * h * g⁻¹) '' (Representation.stabilizer
      (locallyConstantCoind P ρ) x : Set G))
    exact ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)).isOpenMap _ hx

/-- Postcomposition on smooth induction restricts the existing coinduction map. -/
def smoothInductionMap (f : ρ.IntertwiningMap σ) :
    (smoothInduction P ρ).IntertwiningMap (smoothInduction P σ) where
  toLinearMap := (locallyConstantCoindMap f).toLinearMap.restrict fun x hx => by
    exact Subgroup.isOpen_mono ((locallyConstantCoindMap f).stabilizer_le x) hx
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext h
    rfl

@[simp] theorem smoothInductionMap_apply (f : ρ.IntertwiningMap σ)
    (x : smoothInductionV P ρ) (g : G) :
    (smoothInductionMap f x).val.val.val g = f (x.val.val.val g) :=
  locallyConstantCoindMap_apply f x.val g

private theorem stabilizer_smoothInduction_eq (x : smoothInductionV P ρ) :
    Representation.stabilizer (smoothInduction P ρ) x =
      Representation.stabilizer (locallyConstantCoind P ρ) x.val := by
  ext g
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- Every native induced vector has an open stabilizer, with no compact
quotient assumption. The concrete Borel comparison below also exposes
Core's shared smoothness predicate on the locally constant model. -/
theorem smoothInduction_isSmooth (x : smoothInductionV P ρ) :
    IsOpen {g : G | smoothInduction P ρ g x = x} := by
  change IsOpen (Representation.stabilizer (smoothInduction P ρ) x : Set G)
  rw [stabilizer_smoothInduction_eq]
  exact x.property

/-- Exactness preserves exact pairs, not only split or short exact sequences. -/
def SmoothInductionExactness (f : ρ.IntertwiningMap σ) (g : σ.IntertwiningMap τ) :
    Prop :=
  Function.Exact f g → Function.Exact (smoothInductionMap f) (smoothInductionMap g)

/-- The full classical comparison, including preservation and reflection of
injective and surjective maps. -/
def SmoothInductionMapComparison (f : ρ.IntertwiningMap σ) : Prop :=
  (Function.Injective (smoothInductionMap f) ↔ Function.Injective f) ∧
  (Function.Surjective (smoothInductionMap f) ↔ Function.Surjective f)

private def coindDoubleCosetStabilizer (L : Subgroup G) (r : G) : Subgroup P :=
  L.comap ((MulAut.conj r⁻¹).toMonoidHom.comp P.subtype)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem mem_coindDoubleCosetStabilizer (L : Subgroup G) (r : G) (p : P) :
    p ∈ coindDoubleCosetStabilizer L r ↔ r⁻¹ * p.val * r ∈ L := by
  simp [coindDoubleCosetStabilizer]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem mk_doubleCosetExpr {P L : Subgroup G}
    {q : DoubleCoset.Quotient (P : Set G) (L : Set G)} {r : G}
    (hr : DoubleCoset.mk P L r = q) (p : P) (u : L) :
    DoubleCoset.mk P L (p.val * r * u.val) = q := by
  rw [DoubleCoset.mk_mul_mem u, DoubleCoset.mk_mem_mul p, hr]

private theorem assembleDoubleCosets (L : Subgroup G) (hL : IsOpen (L : Set G))
    (r : DoubleCoset.Quotient (P : Set G) (L : Set G) → G)
    (hr : ∀ q, DoubleCoset.mk P L (r q) = q)
    (v : DoubleCoset.Quotient (P : Set G) (L : Set G) → V)
    (hfix : ∀ q, ∀ p ∈ coindDoubleCosetStabilizer L (r q), ρ p (v q) = v q) :
    ∃ x : smoothInductionV P ρ, ∀ q (p : P) (u : L),
      x.val.val.val (p.val * r q * u.val) = ρ p (v q) := by
  classical
  let C := DoubleCoset.Quotient (P : Set G) (L : Set G)
  have cover (g : G) : ∃ (q : C) (p : P) (u : L), g = p.val * r q * u.val := by
    let q := DoubleCoset.mk P L g
    obtain ⟨p, hp, u, hu, he⟩ := DoubleCoset.eq.mp (hr q)
    exact ⟨q, ⟨p, hp⟩, ⟨u, hu⟩, he⟩
  let good (g : G) (z : V) :=
    ∃ (q : C) (p : P) (u : L), g = p.val * r q * u.val ∧ z = ρ p (v q)
  have huniq (g : G) : ∃! z, good g z := by
    obtain ⟨q, p, u, hg⟩ := cover g
    refine ⟨ρ p (v q), ⟨q, p, u, hg, rfl⟩, ?_⟩
    rintro z ⟨q', p', u', hg', rfl⟩
    have hq : q' = q := (mk_doubleCosetExpr (hr q') p' u').symm.trans
      ((congrArg (DoubleCoset.mk P L) (hg'.symm.trans hg)).trans (mk_doubleCosetExpr (hr q) p u))
    subst q'
    have hconj : (r q)⁻¹ * (p⁻¹ * p' : P).val * r q = u.val * u'.val⁻¹ := by
      change (r q)⁻¹ * (p.val⁻¹ * p'.val) * r q = _
      calc
        _ = (r q)⁻¹ * p.val⁻¹ * (p'.val * r q * u'.val) * u'.val⁻¹ := by group
        _ = (r q)⁻¹ * p.val⁻¹ * (p.val * r q * u.val) * u'.val⁻¹ := by rw [← hg', hg]
        _ = _ := by group
    have hh : p⁻¹ * p' ∈ coindDoubleCosetStabilizer L (r q) := by
      rw [mem_coindDoubleCosetStabilizer, hconj]
      exact L.mul_mem u.property (L.inv_mem u'.property)
    calc
      ρ p' (v q) = ρ p (ρ (p⁻¹ * p') (v q)) := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
      _ = _ := by rw [hfix q _ hh]
  let F (g : G) : V := (huniq g).choose
  have hF (q : C) (p : P) (u : L) :
      F (p.val * r q * u.val) = ρ p (v q) :=
    ((huniq _).choose_spec.2 _ ⟨q, p, u, rfl, rfl⟩).symm
  have hleft (p : P) (g : G) : F (p.val * g) = ρ p (F g) := by
    obtain ⟨q, p', u, rfl⟩ := cover g
    rw [show p.val * (p'.val * r q * u.val) = (p * p').val * r q * u.val by
      simp only [Subgroup.coe_mul, mul_assoc], hF, hF, map_mul, Module.End.mul_apply]
  have hright (g : G) (u : L) : F (g * u.val) = F g := by
    obtain ⟨q, p, u', rfl⟩ := cover g
    rw [show p.val * r q * u'.val * u.val = p.val * r q * (u' * u).val by
      simp only [Subgroup.coe_mul, mul_assoc], hF, hF]
  have hLC : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_isOpen_fiber_apply).2
    intro g
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    have hop : IsOpen ((fun z : G => x⁻¹ * z) ⁻¹' (L : Set G)) :=
      hL.preimage (continuous_const.mul continuous_id)
    have hxU : x ∈ (fun z : G => x⁻¹ * z) ⁻¹' (L : Set G) := by
      change x⁻¹ * x ∈ L
      rw [inv_mul_cancel]
      exact L.one_mem
    filter_upwards [hop.mem_nhds hxU] with z hz
    change x⁻¹ * z ∈ L at hz
    have h := hright x ⟨x⁻¹ * z, hz⟩
    change F (x * (x⁻¹ * z)) = F x at h
    rw [mul_inv_cancel_left] at h
    exact h.trans hx
  have hcoind : F ∈ Representation.coindV P.subtype ρ := by
    exact hleft
  let a : locallyConstantCoindV P ρ := ⟨⟨F, hcoind⟩, hLC⟩
  have ha : a ∈ smoothInductionV P ρ := by
    change IsOpen (Representation.stabilizer (locallyConstantCoind P ρ) a : Set G)
    apply Subgroup.isOpen_mono (H₁ := L) ?_ hL
    intro u hu
    apply Subtype.ext
    apply Subtype.ext
    exact funext fun g => hright g ⟨u, hu⟩
  exact ⟨⟨a, ha⟩, hF⟩

private theorem coindDoubleCosetStabilizer_isCompact (hP : IsClosed (P : Set G))
    (L : Subgroup G) (hL : IsCompact (L : Set G)) (r : G) :
    IsCompact (coindDoubleCosetStabilizer (P := P) L r : Set P) := by
  let e := (Homeomorph.mulLeft r⁻¹).trans (Homeomorph.mulRight r)
  have hc := hP.isClosedEmbedding_subtypeVal.isCompact_preimage (e.isCompact_preimage.mpr hL)
  convert hc using 1
  ext p
  exact mem_coindDoubleCosetStabilizer L r p

private theorem exists_smoothInduction_preimage (hP : IsClosed (P : Set G))
    (K : Subgroup G) (hKc : IsCompact (K : Set G)) (hKo : IsOpen (K : Set G))
    (f : ρ.IntertwiningMap σ) (hρ : IsSmooth ρ) (y : smoothInductionV P σ)
    (hImage : ∀ a : G, ∃ w : V, f w = y.val.val.val a) :
    ∃ x : smoothInductionV P ρ, smoothInductionMap f x = y := by
  let S := Representation.stabilizer (locallyConstantCoind P σ) y.val
  let L := K ⊓ S
  have hSo : IsOpen (S : Set G) := by
    change IsOpen (Representation.stabilizer (locallyConstantCoind P σ) y.val : Set G)
    rw [← stabilizer_smoothInduction_eq y]
    exact smoothInduction_isSmooth y
  have hLo : IsOpen (L : Set G) := hKo.inter hSo
  have hLc : IsCompact (L : Set G) := hKc.inter_right (S.isClosed_of_isOpen hSo)
  have hRight (a : G) (u : L) : y.val.val.val (a * u.val) = y.val.val.val a :=
    congrArg (fun z : locallyConstantCoindV P σ => z.val.val a)
      (show locallyConstantCoind P σ u.val y.val = y.val from u.property.2)
  let C := DoubleCoset.Quotient (P : Set G) (L : Set G)
  have hLocal (q : C) : ∃ v : V, f v = y.val.val.val q.out ∧
      ∀ p ∈ coindDoubleCosetStabilizer L q.out, ρ p v = v := by
    let J := coindDoubleCosetStabilizer (P := P) L q.out
    have hJ := coindDoubleCosetStabilizer_isCompact hP L hLc q.out
    have hy : y.val.val.val q.out ∈ Representation.invariants (σ.comp J.subtype) := by
      intro p
      change σ p.val (y.val.val.val q.out) = y.val.val.val q.out
      have hleft := y.val.val.property p.val q.out
      change y.val.val.val (p.val.val * q.out) = _ at hleft
      rw [← hleft]
      have hu := (mem_coindDoubleCosetStabilizer L q.out p.val).1 p.property
      rw [show p.val.val * q.out = q.out * (q.out⁻¹ * p.val.val * q.out) by group]
      exact hRight q.out ⟨_, hu⟩
    obtain ⟨w, hw⟩ := hImage q.out
    obtain ⟨z, hz⟩ := exists_fixed_preimage J hJ f hρ ⟨_, hy⟩ w hw
    exact ⟨z.val, congrArg Subtype.val hz, fun p hp => z.property ⟨p, hp⟩⟩
  choose v hv hfix using hLocal
  obtain ⟨x, hx⟩ := assembleDoubleCosets L hLo (fun q : C => q.out)
    DoubleCoset.out_eq' v hfix
  refine ⟨x, Subtype.ext (Subtype.ext (Subtype.ext (funext fun a => ?_)))⟩
  change f (x.val.val.val a) = y.val.val.val a
  let q := DoubleCoset.mk P L a
  obtain ⟨p, hp, u, hu, ha⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' q)
  rw [ha, hx q ⟨p, hp⟩ ⟨u, hu⟩, f.isIntertwining, hv, hRight _ ⟨u, hu⟩]
  exact (y.val.val.property ⟨p, hp⟩ q.out).symm

/-- Exactness of smooth induction from a closed subgroup. A single compact
open subgroup suffices; the quotient need not be compact. -/
theorem smoothInduction_exact (hP : IsClosed (P : Set G))
    (K : Subgroup G) (hKc : IsCompact (K : Set G)) (hKo : IsOpen (K : Set G))
    (hρ : IsSmooth ρ) (f : ρ.IntertwiningMap σ) (g : σ.IntertwiningMap τ) :
    SmoothInductionExactness f g := by
  intro hfg y
  constructor
  · intro hy
    apply exists_smoothInduction_preimage hP K hKc hKo f hρ y
    intro a
    apply (hfg _).1
    have h := congrArg (fun z : smoothInductionV P τ => z.val.val.val a) hy
    exact h
  · rintro ⟨x, rfl⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext a
    change g (f (x.val.val.val a)) = 0
    exact (hfg _).2 ⟨_, rfl⟩

section Reflection

variable [T2Space G] [TotallyDisconnectedSpace G]

/-- Every identity neighborhood contains a compact open subgroup
when one compact open subgroup exists. -/
theorem exists_small_compactOpenSubgroup (K : Subgroup G) (hKc : IsCompact (K : Set G))
    (hKo : IsOpen (K : Set G)) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ L : Subgroup G, IsOpen (L : Set G) ∧ IsCompact (L : Set G) ∧ (L : Set G) ⊆ U := by
  let : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hUK : Subtype.val ⁻¹' U ∈ 𝓝 (1 : K) :=
    (continuous_subtype_val.tendsto (1 : K)) hU
  obtain ⟨W, ⟨hW, hW1⟩, hWU⟩ := (nhds_basis_isClopen (1 : K)).mem_iff.1 hUK
  obtain ⟨L, hL⟩ :=
    IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hW hW1
  refine ⟨L.toSubgroup.map K.subtype, ?_, ?_, ?_⟩
  · exact hKo.isOpenEmbedding_subtypeVal.isOpenMap _ L.isOpen
  · exact L.isClosed.isCompact.image continuous_subtype_val
  · rintro _ ⟨l, hl, rfl⟩
    exact hWU (hL hl)

private theorem exists_smoothInducedVector_at_one (K : Subgroup G) (hKc : IsCompact (K : Set G))
    (hKo : IsOpen (K : Set G)) (hρ : IsSmooth ρ) (v : V) :
    ∃ x : smoothInductionV P ρ, x.val.val.val 1 = v ∧
      ∀ a : G, x.val.val.val a = 0 ∨ ∃ p : P, x.val.val.val a = ρ p v := by
  classical
  obtain ⟨O, hO, he⟩ := isOpen_induced_iff.1 (hρ v)
  have hO1 : (1 : G) ∈ O := by
    have h1 : (1 : P) ∈ {p : P | ρ p v = v} := by simp
    rwa [← he] at h1
  obtain ⟨L, hL, _, hLO⟩ := exists_small_compactOpenSubgroup K hKc hKo (hO.mem_nhds hO1)
  let C := DoubleCoset.Quotient (P : Set G) (L : Set G)
  let q₀ : C := DoubleCoset.mk P L 1
  let r (q : C) := if q = q₀ then 1 else q.out
  let w (q : C) := if q = q₀ then v else 0
  have hr (q : C) : DoubleCoset.mk P L (r q) = q := by
    by_cases hq : q = q₀
    · simp [r, hq, q₀]
    · simpa [r, hq] using DoubleCoset.out_eq' q
  have hfix (q : C) (p : P) (hp : p ∈ coindDoubleCosetStabilizer L (r q)) :
      ρ p (w q) = w q := by
    by_cases hq : q = q₀
    · have hl : p.val ∈ L := by
        simpa [r, hq] using (mem_coindDoubleCosetStabilizer L (r q) p).1 hp
      have hpo : p ∈ Subtype.val ⁻¹' O := hLO hl
      rw [he] at hpo
      change ρ p v = v at hpo
      simpa [w, hq] using hpo
    · simp [w, hq]
  obtain ⟨x, hx⟩ := assembleDoubleCosets L hL r hr w hfix
  refine ⟨x, ?_, ?_⟩
  · simpa [r, w] using hx q₀ (1 : P) (1 : L)
  · intro a
    let q := DoubleCoset.mk P L a
    obtain ⟨p, hp, u, hu, ha⟩ := DoubleCoset.eq.mp (hr q)
    have hv : x.val.val.val a = ρ ⟨p, hp⟩ (w q) :=
      (congrArg x.val.val.val ha).trans (hx q ⟨p, hp⟩ ⟨u, hu⟩)
    by_cases hq : q = q₀
    · exact Or.inr ⟨⟨p, hp⟩, by simpa [w, hq] using hv⟩
    · exact Or.inl (by simpa [w, hq] using hv)

/-- Casselman's comparison of injectivity and surjectivity for the canonical
smooth induction map. Only the source and target representations need be smooth. -/
theorem smoothInduction_mapComparison (hP : IsClosed (P : Set G))
    (K : Subgroup G) (hKc : IsCompact (K : Set G)) (hKo : IsOpen (K : Set G))
    (hρ : IsSmooth ρ) (hσ : IsSmooth σ) (f : ρ.IntertwiningMap σ) :
    SmoothInductionMapComparison f := by
  constructor
  · constructor
    · intro h x y hxy
      have hzero : f (x-y) = 0 := by rw [map_sub, hxy, sub_self]
      obtain ⟨z, hz, horbit⟩ := exists_smoothInducedVector_at_one K hKc hKo hρ (x-y)
      have hz₀ : smoothInductionMap f z = 0 := by
        apply Subtype.ext
        apply Subtype.ext
        apply Subtype.ext
        funext a
        change f (z.val.val.val a) = 0
        rcases horbit a with ha | ⟨p, hp⟩
        · rw [ha, map_zero]
        · rw [hp, f.isIntertwining, hzero, map_zero]
      have hz' : z = 0 := h (show smoothInductionMap f z = smoothInductionMap f 0 by
        rw [hz₀, map_zero])
      have hzv := congrArg (fun z : smoothInductionV P ρ => z.val.val.val 1) hz'
      exact sub_eq_zero.1 (hz.symm.trans hzv)
    · intro h x y hxy
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      funext a
      exact h (congrArg (fun z : smoothInductionV P σ => z.val.val.val a) hxy)
  · constructor
    · intro h y
      obtain ⟨z, hz, _⟩ := exists_smoothInducedVector_at_one K hKc hKo hσ y
      obtain ⟨x, hx⟩ := h z
      refine ⟨x.val.val.val 1, ?_⟩
      have hv := congrArg (fun z : smoothInductionV P σ => z.val.val.val 1) hx
      exact hv.trans hz
    · intro h y
      exact exists_smoothInduction_preimage hP K hKc hKo f hρ y fun a => h (y.val.val.val a)

end Reflection

section FinitePlace

open Matrix NumberField MulOpposite
open TruthMines.Core.NumberTheory.Arith

variable {F : Type*} [Field F] [NumberField F]

/-- The actual finite-place general linear group is totally disconnected. -/
theorem finitePlaceGL_totallyDisconnected (n : ℕ) (v : FinPlace F) :
    TotallyDisconnectedSpace (FinitePlaceGL n v) := by
  let A := Matrix (Fin n) (Fin n) (Place.fin v).Completion
  let : TotallyDisconnectedSpace A :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin n → Fin n → (Place.fin v).Completion))
  let : TotallyDisconnectedSpace Aᵐᵒᵖ :=
    (opHomeomorph (M := A)).symm.isEmbedding.isTotallyDisconnected_range.1
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  exact (Units.isEmbedding_embedProduct (M := A)).isTotallyDisconnected_range.1
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- On the actual finite-place general linear group, the map comparison
does not require any unrelated second intertwiner or exact pair. -/
theorem finitePlace_smoothInduction_mapComparison (n : ℕ) (v : FinPlace F)
    {P : Subgroup (FinitePlaceGL n v)} (hP : IsClosed (P : Set (FinitePlaceGL n v)))
    {ρ : Representation ℂ P V} {σ : Representation ℂ P W}
    (hρ : IsSmooth ρ) (hσ : IsSmooth σ) (f : ρ.IntertwiningMap σ) :
    SmoothInductionMapComparison f := by
  let : TotallyDisconnectedSpace (FinitePlaceGL n v) := finitePlaceGL_totallyDisconnected n v
  exact smoothInduction_mapComparison hP _
    (finitePlaceIntegralSubgroup_isCompact n v) (finitePlaceIntegralSubgroup_isOpen n v) hρ hσ f

/-- Exactness for a closed subgroup of the actual finite-place general
linear group, with no extra topology choice or target-smoothness datum. -/
theorem finitePlace_smoothInduction_exact (n : ℕ) (v : FinPlace F)
    {P : Subgroup (FinitePlaceGL n v)} (hP : IsClosed (P : Set (FinitePlaceGL n v)))
    {ρ : Representation ℂ P V} {σ : Representation ℂ P W} {τ : Representation ℂ P U}
    (hρ : IsSmooth ρ) (f : ρ.IntertwiningMap σ) (g : σ.IntertwiningMap τ) :
    SmoothInductionExactness f g :=
  smoothInduction_exact hP _
    (finitePlaceIntegralSubgroup_isCompact n v) (finitePlaceIntegralSubgroup_isOpen n v) hρ f g

/-- Iwasawa's compact integral representatives make every locally
constant Borel-induced vector smooth, for arbitrary coefficients. -/
theorem finitePlace_upperBorel_coind_isSmooth (n : ℕ) (v : FinPlace F)
    (σ : Representation ℂ (upperBorel (F := (Place.fin v).Completion) n) V) :
    IsSmooth (G := FinitePlaceGL n v) (V := locallyConstantCoindV (upperBorel n) σ)
      (locallyConstantCoind (upperBorel n) σ) := by
  intro x
  let P := upperBorel (F := (Place.fin v).Completion) n
  let K := finitePlaceIntegralSubgroup n v
  have hcover (a : FinitePlaceGL n v) (_ : x.val.val a ≠ 0) :
      ∃ b : P, ∃ k ∈ K, a = P.subtype b * k := by
    obtain ⟨b, hb, k, hk, he⟩ := finitePlace_iwasawa n v a
    exact ⟨⟨b, hb⟩, k, hk, he⟩
  obtain ⟨O, hO, hO1, hRight⟩ :=
    Whittaker.exists_covariant_compact_right_neighborhood P.subtype
      (fun b y => σ b y) x.val.val x.prop x.val.prop
      (finitePlaceIntegralSubgroup_isCompact n v) hcover
  change IsOpen ((locallyConstantCoind P σ).stabilizer x : Set (FinitePlaceGL n v))
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  refine Filter.mem_of_superset (hO.mem_nhds hO1) (fun k hk => ?_)
  change locallyConstantCoind P σ k x = x
  apply Subtype.ext
  apply Subtype.ext
  funext p
  exact hRight p k hk

/-- The model comparison is a representation equivalence, not only an
equality saying that the smooth submodule is the whole space. -/
def finitePlace_upperBorel_smoothInductionEquiv (n : ℕ) (v : FinPlace F)
    (σ : Representation ℂ (upperBorel (F := (Place.fin v).Completion) n) V) :
    (smoothInduction (upperBorel n) σ).Equiv (locallyConstantCoind (upperBorel n) σ) := by
  let j : (smoothInduction (upperBorel n) σ).IntertwiningMap
      (locallyConstantCoind (upperBorel n) σ) :=
    ⟨(smoothInductionV (upperBorel n) σ).subtype, fun _ => rfl⟩
  refine j.ofBijective ⟨Subtype.val_injective, fun y => ?_⟩
  exact ⟨⟨y, finitePlace_upperBorel_coind_isSmooth n v σ y⟩, rfl⟩

@[simp] theorem finitePlace_upperBorel_smoothInductionEquiv_apply (n : ℕ) (v : FinPlace F)
    (σ : Representation ℂ (upperBorel (F := (Place.fin v).Completion) n) V)
    (x : smoothInductionV (upperBorel n) σ) :
    finitePlace_upperBorel_smoothInductionEquiv n v σ x = x.val := rfl

/-- Exactness on the actual Core Borel-induced representations, obtained
by the compact Iwasawa comparison rather than by assuming an
independent induction model or an exact coinduction functor. -/
theorem finitePlace_upperBorel_locallyConstantCoind_exact (n : ℕ) (v : FinPlace F)
    {ρ : Representation ℂ (upperBorel (F := (Place.fin v).Completion) n) V}
    {σ : Representation ℂ (upperBorel (F := (Place.fin v).Completion) n) W}
    {τ : Representation ℂ (upperBorel (F := (Place.fin v).Completion) n) U}
    (hρ : IsSmooth ρ) (f : ρ.IntertwiningMap σ) (g : σ.IntertwiningMap τ)
    (hfg : Function.Exact f g) :
    Function.Exact (locallyConstantCoindMap f) (locallyConstantCoindMap g) := by
  let B := upperBorel (F := (Place.fin v).Completion) n
  let i := finitePlace_upperBorel_smoothInductionEquiv n v ρ
  let j := finitePlace_upperBorel_smoothInductionEquiv n v σ
  let k := finitePlace_upperBorel_smoothInductionEquiv n v τ
  have hB : IsClosed (B : Set (FinitePlaceGL n v)) := Whittaker.FlagGeometry.upperBorel_isClosed
  have he := finitePlace_smoothInduction_exact n v hB hρ f g hfg
  intro y
  constructor
  · intro hy
    have hz : smoothInductionMap g (j.symm y) = 0 := by
      apply k.injective
      change locallyConstantCoindMap g (j (j.symm y)) = k 0
      rw [j.apply_symm_apply, hy, map_zero]
    obtain ⟨x, hx⟩ := (he (j.symm y)).1 hz
    refine ⟨i x, ?_⟩
    change j (smoothInductionMap f x) = y
    rw [hx, j.apply_symm_apply]
  · rintro ⟨x, rfl⟩
    let y := smoothInductionMap f (i.symm x)
    have hz : smoothInductionMap g y = 0 := (he y).2 ⟨i.symm x, rfl⟩
    have hv : j y = locallyConstantCoindMap f x := by
      change locallyConstantCoindMap f (i (i.symm x)) = locallyConstantCoindMap f x
      rw [i.apply_symm_apply]
    change locallyConstantCoindMap g (locallyConstantCoindMap f x) = 0
    rw [← hv]
    change k (smoothInductionMap g y) = 0
    rw [hz, map_zero]

/-- The existing normalized unramified principal series is canonically
the true smooth induction of its normalized Borel character. -/
def smoothInduction_unramifiedEquiv (n : ℕ) (v : FinPlace F) (α : Fin n → ℂˣ) :
    (smoothInduction (upperBorel n)
      (characterRepresentation (normalizedUnramifiedCharacter v α))).Equiv
      (unramifiedPrincipalSeries v α) :=
  finitePlace_upperBorel_smoothInductionEquiv n v
    (characterRepresentation (normalizedUnramifiedCharacter v α))

@[simp] theorem smoothInduction_unramifiedEquiv_apply (n : ℕ) (v : FinPlace F)
    (α : Fin n → ℂˣ)
    (x : smoothInductionV (upperBorel n) (characterRepresentation (normalizedUnramifiedCharacter v α)))
    (p : FinitePlaceGL n v) :
    (smoothInduction_unramifiedEquiv n v α x).val.val p = x.val.val.val p := rfl

end FinitePlace

end TruthMines.Core.NumberTheory.Automorphic
