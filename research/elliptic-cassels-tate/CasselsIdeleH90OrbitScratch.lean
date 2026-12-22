import CasselsIdeleH90LocalScratch
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

open TruthMines.Core.NumberTheory.Arith
open Filter MulAction CategoryTheory groupCohomology Rep
open CasselsIdeleH90LocalScratch
open scoped Classical

set_option autoImplicit false

noncomputable section
namespace CasselsIdeleH90OrbitScratch

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L]

local notation "i" => algebraMap K L
local notation "G" => Gal(L/K)

def isolate (w : Place L) : Idele L →* Idele L :=
  (Idele.single w).comp (Idele.eval w)

theorem isolate_smul (g : G) (w : Place L) (x : Idele L) :
    isolate (g • w) (g • x) = g • isolate w x := by
  change Idele.single (g • w) ((g • x) (g • w)) = g • Idele.single w (x w)
  rw [Idele.smul_apply,Idele.smul_single]

def orbitCandidate (c : G → Idele L) (w : Place L) (b : w.Completionˣ) (g : G) : Idele L :=
  (g • Idele.single w b) / isolate (g • w) (c g)

theorem orbitCandidate_mul (c : G → Idele L)
    (hc : ∀ g k, c (g*k) = (g • c k) * c g)
    (w : Place L) (b : w.Completionˣ) (g h : G) :
    orbitCandidate c w b (g*h) =
      (g • orbitCandidate c w b h) / isolate ((g*h) • w) (c g) := by
  unfold orbitCandidate
  rw [hc, map_mul,mul_smul,mul_smul,isolate_smul,smul_div',div_mul_eq_div_div]

theorem orbitCandidate_stabilizer (c : G → Idele L)
    (w : Place L) (b : w.Completionˣ) (g : G) (hg : g • w = w)
    (hb : c g w = ((g • Idele.single w b) w) / b) :
    orbitCandidate c w b g = Idele.single w b := by
  let t := Idele.single w b
  have ht : isolate w t = t := by
    change Idele.single w (Idele.single w b w) = _
    rw [Idele.single_same]
  have hgt : isolate w (g • t) = g • t := by
    have h := isolate_smul g w t
    rw [hg,ht] at h
    exact h
  unfold orbitCandidate
  rw [hg]
  change (g • t) / Idele.single w (c g w) = t
  nth_rw 1 [← hgt]
  change Idele.single w ((g • t) w) / Idele.single w (c g w) = Idele.single w b
  rw [← map_div,hb,div_div_cancel]

theorem orbitCandidate_independent (c : G → Idele L)
    (hc : ∀ g k, c (g*k) = (g • c k) * c g)
    (w : Place L) (b : w.Completionˣ)
    (hb : ∀ g : G, g • w = w → c g w = ((g • Idele.single w b) w) / b)
    (g h : G) (hw : g • w = h • w) :
    orbitCandidate c w b g = orbitCandidate c w b h := by
  let k := g⁻¹*h
  have hk : k • w = w := by
    change (g⁻¹*h) • w = w
    rw [mul_smul,← hw,inv_smul_smul]
  have hgk : g*k = h := by simp only [k,mul_inv_cancel_left]
  have hproof := orbitCandidate_mul c hc w b g k
  rw [orbitCandidate_stabilizer c w b k hk (hb k hk),hgk,← hw] at hproof
  exact hproof.symm

/-- Glue orbit-by-orbit Hilbert 90 solutions in the genuine restricted
product. Outside a finite set the chosen witnesses and the cocycle are units. -/
theorem idele_coboundary_of_local_witnesses
    (c : G → Idele L) (hc : ∀ g k, c (g*k) = (g • c k) * c g)
    (S : Set (Place K)) (hS : S.Finite)
    (w : ∀ v : Place K, Place.Above i v)
    (b : ∀ v : Place K, (w v).val.Completionˣ)
    (hb : ∀ v g, g • (w v).val = (w v).val →
      c g (w v).val = ((g • Idele.single (w v).val (b v)) (w v).val) / b v)
    (hunit : ∀ v ∉ S, b v ∈ (w v).val.subgroup) :
    ∃ y : Idele L, ∀ g : G, c g = (g • y) / y := by
  have hd (x : Place L) : ∃ k : G, k • (w (x.comap i)).val = x :=
    Place.exists_smul (w (x.comap i)).prop
  let k (x : Place L) : G := (hd x).choose
  have hk (x : Place L) : k x • (w (x.comap i)).val = x := (hd x).choose_spec
  let O (v : Place K) := orbitCandidate c (w v).val (b v)
  let y₀ (x : Place L) : x.Completionˣ := O (x.comap i) (k x) x
  have hC : ∀ᶠ x : Place L in cofinite, ∀ g : G, c g x ∈ x.subgroup :=
    eventually_all.2 fun g => (c g).prop
  have hSome : ∀ᶠ x : Place L in cofinite, x.comap i ∉ S :=
    (Place.tendsto_comap i).eventually hS.eventually_cofinite_notMem
  let y : Idele L := ⟨y₀,by
    filter_upwards [hC,hSome] with x hc' hS'
    let v := x.comap i
    change orbitCandidate c (w v).val (b v) (k x) x ∈ x.subgroup
    unfold orbitCandidate
    change ((k x • Idele.single (w v).val (b v)) x) /
      (isolate (k x • (w v).val) (c (k x))) x ∈ x.subgroup
    apply x.subgroup.div_mem
    · rw [Idele.smul_single]
      have hInt : ∀ z : Place L, Idele.single (k x • (w v).val)
          (Place.mapUnits (Place.comap_smul_self (k x) (w v).val) (b v)) z ∈ z.subgroup := by
        intro z
        by_cases hz : z = k x • (w v).val
        · subst z
          rw [Idele.single_same]
          exact (Place.mapUnits_mem _ _).2 (hunit v hS')
        · rw [Idele.single_ne hz]
          exact z.subgroup.one_mem
      exact hInt x
    · rw [hk x]
      change Idele.single x (c (k x) x) x ∈ x.subgroup
      rw [Idele.single_same]
      exact hc' (k x)⟩
  refine ⟨y,fun g => Idele.ext (fun x => ?_)⟩
  obtain ⟨t,rfl⟩ := (MulAction.toPerm g).surjective x
  let v := t.comap i
  have hv : (g • t).comap i = v := Place.comap_smul g t
  have heq : (k (g • t)) • (w v).val = (g * k t) • (w v).val := by
    rw [mul_smul,hk t,← hv]
    exact hk (g • t)
  have ho : O v (k (g • t)) = O v (g*k t) :=
    orbitCandidate_independent c hc (w v).val (b v) (hb v) _ _ heq
  have hy : y (g • t) = (g • O v (k t)) (g • t) / c g (g • t) := by
    change (O ((g • t).comap i) (k (g • t))) (g • t) = _
    rw [hv,ho]
    dsimp only [O]
    rw [orbitCandidate_mul c hc]
    change ((g • O v (k t)) (g • t)) /
      (isolate ((g*k t) • (w v).val) (c g)) (g • t) = _
    rw [mul_smul,hk t]
    change _ / Idele.single (g • t) (c g (g • t)) (g • t) = _
    rw [Idele.single_same]
  have he : (g • O v (k t)) (g • t) = (g • y) (g • t) := by
    rw [Idele.smul_apply,Idele.smul_apply]
    rfl
  change c g (g • t) = (g • y) (g • t) / y (g • t)
  rw [hy,he,div_div_cancel]

theorem local_witness_for_orbit (c : G → Idele L)
    (hc : ∀ g k, c (g*k) = (g • c k) * c g)
    (s : Set Nat.Primes)
    (hr : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE i = 1)
    {v : Place K} {w : Place L} (h : w.comap i = v) :
    ∃ b : w.Completionˣ, (∀ g : G, g • w = w →
      c g w = (g • Idele.single w b) w / b) ∧
      (v ∉ places K s → b ∈ w.subgroup) := by
  let := Place.mapAlgebra _ h
  obtain ⟨b,hb⟩ := stabilizer_cocycle_is_coboundary h c hc
  have hconvert (b₁ : w.Completionˣ)
      (hb₁ : ∀ g : MulAction.stabilizer G w, c g.val w = (Place.stabilizerEquiv h g) • b₁ / b₁)
      (g : G) (hg : g • w = w) : c g w = (g • Idele.single w b₁) w / b₁ := by
    let g' : MulAction.stabilizer G w := ⟨g,hg⟩
    rw [stabilizer_component_action h g',Idele.single_same]
    exact hb₁ g'
  by_cases hv : v ∈ places K s
  · exact ⟨b,hconvert b hb,fun h => (h hv).elim⟩
  · cases w with
    | inf w =>
      exfalso
      rw [Place.comap_inf] at h
      exact hv (h ▸ inf_mem_places _)
    | fin w =>
      have hq : Place.fin (w.comap i) = v := h
      subst v
      have he : w.relE i = 1 := hr w (fun hs => hv ((fin_mem_places _).2 (by
        simpa only [FinPlace.resPrime_comap] using hs)))
      obtain ⟨u,hu,hu'⟩ := adjust_local_coboundary_to_unit (v := w.comap i) (w := w) rfl he b
      refine ⟨u,hconvert u (fun g => (hb g).trans (hu' g).symm),fun _ => hu⟩

/-- Idèle Hilbert 90 over the existing restricted product, with no cyclicity
requirement. The choice of integral local witnesses is needed for the non-
archimedean tail; arbitrary componentwise witnesses would not suffice. -/
theorem idele_hilbert90 (c : G → Idele L) (hc : ∀ g k, c (g*k) = (g • c k) * c g) :
    ∃ y : Idele L, ∀ g : G, c g = (g • y) / y := by
  let R : Set (FinPlace L) := {w | w.relE i ≠ 1}
  have hR : R.Finite := eventually_cofinite.1 (FinPlace.eventually_relE i)
  let s := FinPlace.resPrime '' R
  have hs : s.Finite := hR.image _
  have he (w : FinPlace L) (hw : w.resPrime ∉ s) : w.relE i = 1 := by
    by_contra hw'
    exact hw ⟨w,hw',rfl⟩
  let w (v : Place K) : Place.Above i v := Classical.ofNonempty
  choose b hb hb' using fun v => local_witness_for_orbit c hc s he (w v).prop
  exact idele_coboundary_of_local_witnesses c hc (places K s) (places_finite hs) w b hb hb'

abbrev ideleRep (K L : Type) [Field K] [Field L] [NumberField L] [Algebra K L] :
    Rep ℤ Gal(L/K) :=
  Rep.ofMulDistribMulAction Gal(L/K) (Idele L)

/-- Hilbert 90 as a vanishing statement on Mathlib's actual group cohomology. -/
theorem ideleH1_zero (a : groupCohomology.H1 (ideleRep K L)) : a = 0 := by
  refine H1_induction_on (C := fun q => q = 0) a ?_
  intro z
  refine (H1π_eq_zero_iff z).2 ?_
  let f (g : G) : Idele L := (show Additive (Idele L) from z g).toMul
  have hz : IsMulCocycle₁ f :=
    (mem_cocycles₁_iff (A := ideleRep K L) f).1 z.prop
  obtain ⟨y,hy⟩ := idele_hilbert90 f hz
  exact (coboundariesOfIsMulCoboundary₁
    (show IsMulCoboundary₁ f from ⟨y,fun g => (hy g).symm⟩)).prop

/-- The cyclic norm-one form on actual idèles, obtained from the native
first group cohomology by the standard finite cyclic resolution. -/
theorem cyclic_idele_hilbert90 [IsCyclic G] (g : G)
    (hg : ∀ s : G, s ∈ Subgroup.zpowers g) (x : Idele L)
    (hx : (∏ s : G, s • x) = 1) :
    ∃ y : Idele L, (g • y) / y = x := by
  letI : CommGroup G := IsCyclic.commGroup
  let A := ideleRep K L
  let x₀ : A := Additive.ofMul x
  have hn : A.norm.asHom.hom.toLinearMap x₀ = 0 := by
    have hsum : A.norm.asHom.hom.toLinearMap x₀ = ∑ s : G, Additive.ofMul (s • x) := by
      change (∑ s : G, A.ρ s) x₀ = _
      rw [LinearMap.sum_apply]
      rfl
    rw [hsum,← ofMul_prod]
    exact congrArg Additive.ofMul hx
  let z : LinearMap.ker A.norm.asHom.hom.toLinearMap := ⟨x₀,hn⟩
  have hodd : Odd (1 : ℕ) := by decide
  obtain ⟨b,hb⟩ := (FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff A g hg 1 hodd z).1
    (ideleH1_zero _)
  refine ⟨(show Additive (Idele L) from b).toMul,?_⟩
  change A.ρ g b - b = x₀ at hb
  exact congrArg Additive.toMul hb

#print axioms idele_coboundary_of_local_witnesses
#print axioms idele_hilbert90
#print axioms cyclic_idele_hilbert90

end CasselsIdeleH90OrbitScratch
