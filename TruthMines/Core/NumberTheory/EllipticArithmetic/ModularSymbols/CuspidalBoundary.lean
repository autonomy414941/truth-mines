module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.ModularSymbols.UnramifiedHeckePowers
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ModularCurves.Gamma0Cusps
public import Mathlib.Algebra.Exact.Basic
import Mathlib.Data.Nat.Totient

/-!
# Integral cuspidal modular symbols

The cusp-orbit boundary is surjective onto degree-zero integral divisors
on the actual modular cusps. The unramified Hecke action preserves the
cuspidal kernel, including before passing to a torsion-free quotient.

For an index prime to the level, the action on cusp labels preserves the
denominator. Its summand indexed by a divisor $r$ of $n$ acts by the unit
$r^2/n$ with integral multiplicity $r$.
-/

@[expose] public section

open Matrix Matrix.SpecialLinearGroup ModularGroup CongruenceSubgroup
open scoped MatrixGroups BigOperators

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

noncomputable section

-- This is the multiplicity of a single normalized gcd class in one HNF layer.
private theorem countBoundaryGcdLayer {e d k g : ℕ} (he : 0 < e)
    (hd : Nat.Coprime d e) (hg : g ∣ e) :
    (Finset.univ.filter (fun b : Fin e => e.gcd (k+b.val*d) = g)).card =
      (e/g).totient := by
  classical
  let f (b : Fin e) : Fin e := ⟨(k+b.val*d)%e, Nat.mod_lt _ he⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hh : k+d*a.val ≡ k+d*b.val [MOD e] := by
      change (k+d*a.val)%e = (k+d*b.val)%e
      simpa only [Nat.mul_comm d a.val, Nat.mul_comm d b.val] using
        (congrArg Fin.val hab : (k+a.val*d)%e = (k+b.val*d)%e)
    have hm := Nat.ModEq.add_left_cancel' k hh
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hd.symm hm).eq_of_lt_of_lt a.isLt b.isLt)
  have hf_surj : Function.Surjective f := Finite.surjective_of_injective hf
  have hf_gcd (b : Fin e) : e.gcd (f b).val = e.gcd (k+b.val*d) := by
    change e.gcd ((k+b.val*d)%e) = e.gcd (k+b.val*d)
    rw [Nat.gcd_comm e ((k+b.val*d)%e)]
    exact (Nat.gcd_rec e (k+b.val*d)).symm
  rw [Nat.totient_div_of_dvd hg]
  refine Finset.card_bij (fun b _ => (f b).val) ?_ ?_ ?_
  · intro b hb
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (f b).isLt, (hf_gcd b).trans (Finset.mem_filter.mp hb).2⟩
  · intro a _ b _ hab
    exact hf (Fin.ext hab)
  · intro j hj
    have hj' := Finset.mem_filter.mp hj
    obtain ⟨b,hb⟩ := hf_surj ⟨j,Finset.mem_range.mp hj'.1⟩
    have hv : (f b).val = j := congrArg Fin.val hb
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [← hf_gcd b, hv]
      exact hj'.2⟩, hv⟩


-- Normalizing the HNF image of a representative with denominator d leaves
-- the level-denominator d and gives a primitive rational fraction.
private theorem primitiveBoundaryFraction {N n e d a b : ℕ} (he : 0 < e)
    (hn : Nat.Coprime n N) (hen : e ∣ n) (hdN : d ∣ N) (ha : Nat.Coprime a d) :
    let A := (n/e)*a+b*d
    let g := e.gcd A
    Nat.Coprime (A/g) (d*(e/g)) ∧ (d*(e/g)).gcd N = d ∧
      (A/g)*(d*e) = A*(d*(e/g)) := by
  let A := (n/e)*a+b*d
  let g := e.gcd A
  change Nat.Coprime (A/g) (d*(e/g)) ∧ (d*(e/g)).gcd N = d ∧
    (A/g)*(d*e) = A*(d*(e/g))
  have hAd : Nat.Coprime A d :=
    (Nat.coprime_add_mul_right_left _ _ _).mpr
      (((hn.coprime_dvd_left (Nat.div_dvd_of_dvd hen)).coprime_dvd_right hdN).mul_left ha)
  have hgn := Nat.gcd_pos_of_pos_left A he
  have hqe : Nat.Coprime (A/g) (e/g) := (Nat.coprime_div_gcd_div_gcd hgn).symm
  have hqN : Nat.Coprime (e/g) N := hn.coprime_dvd_left ((Nat.div_dvd_of_dvd
    (Nat.gcd_dvd_left e A)).trans hen)
  refine ⟨(hAd.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right e A))).mul_right hqe,
    ?_, ?_⟩
  · rw [Nat.mul_comm d (e/g)]
    exact Nat.gcd_mul_of_coprime_of_dvd hqN hdN
  · calc
      _ = (A/g)*(d*((e/g)*g)) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left e A)]
      _ = ((A/g)*g)*(d*(e/g)) := by ac_rfl
      _ = _ := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right e A)]

-- In the cusp label ring, multiplying the normalized numerator label by
-- the square of its primitive-content gcd gives the same scalar n.
private theorem boundaryLabel_mul_gcd_sq {t n e d a b : ℕ} (hen : e ∣ n) (ht : t ∣ d) :
    let A := (n/e)*a+b*d
    let g := e.gcd A
    ((A/g : ℕ) : ZMod t) * ((e/g : ℕ) : ZMod t) * (g : ZMod t)^2 = (a : ZMod t)*n := by
  let A := (n/e)*a+b*d
  let g := e.gcd A
  change ((A/g : ℕ) : ZMod t) * ((e/g : ℕ) : ZMod t) * (g : ZMod t)^2 = (a : ZMod t)*n
  have h0 : (d : ZMod t) = 0 := by
    obtain ⟨v,hv⟩ := ht
    rw [hv, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  calc
    _ = (((A/g)*g : ℕ) : ZMod t) * (((e/g)*g : ℕ) : ZMod t) := by
      push_cast
      ring
    _ = (A : ZMod t) * e := by
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_right e A), Nat.div_mul_cancel (Nat.gcd_dvd_left e A)]
    _ = (((n/e)*a*e : ℕ) : ZMod t) := by simp [A, h0]
    _ = (a : ZMod t)*n := by
      have h : (n/e)*a*e = a*n := calc
        _ = a*((n/e)*e) := by ac_rfl
        _ = _ := by rw [Nat.div_mul_cancel hen]
      rw [h, Nat.cast_mul]


private def boundaryContent (n d a : ℕ) (i : UnramifiedHeckeIndex n) : ℕ :=
  i.1.val.gcd ((n/i.1.val)*a+i.2.val*d)

private theorem boundaryContent_dvd (n d a : ℕ) (i : UnramifiedHeckeIndex n) :
    boundaryContent n d a i ∣ n :=
  (Nat.gcd_dvd_left _ _).trans (Nat.mem_divisors.mp i.1.property).1

private theorem sum_boundary_totient (n g : ℕ) (hn : 0 < n) (hg : g ∣ n) :
    ∑ e ∈ n.divisors, (if g ∣ e then (e/g).totient else 0) = n/g := by
  have hg0 := Nat.pos_of_dvd_of_pos hg hn
  have hng : 0 < n/g := Nat.div_pos (Nat.le_of_dvd hn hg) hg0
  rw [← Finset.sum_filter]
  calc
    _ = ∑ k ∈ (n/g).divisors, k.totient := by
      refine Finset.sum_bij (fun e _ => e/g) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro e he
        obtain ⟨he, hge⟩ := Finset.mem_filter.mp he
        obtain ⟨k,hk⟩ := (Nat.mem_divisors.mp he).1
        have hquot : e/g ∣ n/g := ⟨k, by
          rw [hk, Nat.mul_comm e k, Nat.mul_div_assoc k hge, Nat.mul_comm]⟩
        exact Nat.mem_divisors.mpr ⟨hquot,hng.ne'⟩
      · intro e he f hf hef
        have hge := (Finset.mem_filter.mp he).2
        have hgf := (Finset.mem_filter.mp hf).2
        rw [← Nat.div_mul_cancel hge, ← Nat.div_mul_cancel hgf, hef]
      · intro k hk
        have hk' := (Nat.mem_divisors.mp hk).1
        have he : k*g ∣ n := by
          simpa only [Nat.div_mul_cancel hg] using Nat.mul_dvd_mul_right hk' g
        refine ⟨k*g, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he,hn.ne'⟩,
          dvd_mul_left g k⟩, Nat.mul_div_cancel _ hg0⟩
    _ = _ := Nat.sum_totient _

private theorem heckeBoundaryIndexMultiplicity (n d a g : ℕ) (hn : 0 < n)
    (hd : Nat.Coprime d n) (hg : g ∣ n) :
    (Finset.univ.filter (fun i : UnramifiedHeckeIndex n => boundaryContent n d a i = g)).card = n/g := by
  classical
  rw [Finset.card_filter, Fintype.sum_sigma]
  have layer (e : ↥n.divisors) :
      ∑ b : Fin e.val, (if boundaryContent n d a ⟨e,b⟩ = g then 1 else 0) =
        if g ∣ e.val then (e.val/g).totient else 0 := by
    by_cases hge : g ∣ e.val
    · rw [ite_eq_left hge, ← Finset.card_filter]
      have h := countBoundaryGcdLayer (k := (n/e.val)*a) (Nat.pos_of_mem_divisors e.property)
        (hd.coprime_dvd_right (Nat.mem_divisors.mp e.property).1) hge
      rw [← h]
      apply congrArg Finset.card
      apply Finset.ext
      intro b
      constructor
      · intro hb
        have hc : boundaryContent n d a ⟨e,b⟩ = g := (Finset.mem_filter.mp hb).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, by
          simpa only [boundaryContent] using hc⟩
      · intro hb
        have hc : e.val.gcd ((n/e.val)*a+b.val*d) = g := (Finset.mem_filter.mp hb).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, by
          simpa only [boundaryContent] using hc⟩
    · rw [ite_eq_right hge]
      refine Finset.sum_eq_zero (fun b _ => ite_eq_right (fun h => hge ?_))
      change e.val.gcd ((n/e.val)*a+b.val*d) = g at h
      exact h ▸ Nat.gcd_dvd_left _ _
  calc
    _ = ∑ e : ↥n.divisors, (if g ∣ e.val then (e.val/g).totient else 0) :=
      Finset.sum_congr rfl (fun e _ => layer e)
    _ = ∑ e ∈ n.divisors, (if g ∣ e then (e/g).totient else 0) :=
      Finset.sum_coe_sort n.divisors (fun e : ℕ => if g ∣ e then (e/g).totient else 0)
    _ = n/g := sum_boundary_totient n g hn hg

private theorem boundary_sum_by_content {V : Type*} [AddCommMonoid V]
    (n d a : ℕ) (hn : 0 < n) (hd : Nat.Coprime d n) (v : ℕ → V) :
    ∑ i : UnramifiedHeckeIndex n, v (boundaryContent n d a i) =
      ∑ g ∈ n.divisors, (n/g) • v g := by
  classical
  calc
    _ = ∑ g ∈ n.divisors, ∑ i ∈ (Finset.univ : Finset (UnramifiedHeckeIndex n))
          with boundaryContent n d a i = g, v g := by
      exact (Finset.sum_fiberwise_of_maps_to' (fun i _ =>
        Nat.mem_divisors.mpr ⟨boundaryContent_dvd n d a i, hn.ne'⟩) v).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [Finset.sum_const, heckeBoundaryIndexMultiplicity n d a g hn hd
        (Nat.mem_divisors.mp hg).1]

private theorem boundaryOrbit_surj (N : ℕ) [NeZero N] :
    Function.Surjective (gamma0CuspOrbitOfPoint N) := by
  intro c
  refine Quotient.inductionOn c ?_
  intro x
  let q : ManinCusps := ⟨x.val, (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
    (Gamma0 N : Subgroup (GL (Fin 2) ℝ))).mp x.property⟩
  exact ⟨q, rfl⟩

private theorem boundaryOrbit_invariant (N : ℕ) [NeZero N] (a : Gamma0Projective N)
    (x : ManinCusps) :
    gamma0CuspOrbitOfPoint N (maninCuspTranslate a.val x) = gamma0CuspOrbitOfPoint N x := by
  obtain ⟨g,hg,he⟩ := Subgroup.mem_map.mp a.property
  rw [← he]
  let z : ManinCusps := ⟨mapGL ℝ g • x.val, x.property.smul_of_mem ⟨g, rfl⟩⟩
  have hz : maninCuspTranslate (projectiveModularQuotient g) x = z :=
    Subtype.ext (maninCuspTranslate_integral_val g x)
  rw [hz]
  exact gamma0CuspOrbitOfPoint_smul N g hg x

/-- Integral divisors of degree zero on the actual Γ₀(N) cusp orbits. -/
abbrev WeightTwoCuspBoundaryTarget (N : ℕ) :=
  (cuspDegree (α := Gamma0Cusps N)).ker

private def boundaryPush (N : ℕ) [NeZero N] :
    CuspDegreeZero →ₗ[ℤ] WeightTwoCuspBoundaryTarget N :=
  LinearMap.codRestrict _ ((Finsupp.lmapDomain ℤ ℤ (gamma0CuspOrbitOfPoint N)).comp
    CuspDegreeZero.subtype) (by
      intro x
      change (cuspDegree.comp (Finsupp.lmapDomain ℤ ℤ (gamma0CuspOrbitOfPoint N))) x.val = 0
      rw [cuspDegree_lmapDomain]
      exact x.property)

private theorem boundaryPush_val (N : ℕ) [NeZero N] (x : CuspDegreeZero) :
    (boundaryPush N x).val = Finsupp.lmapDomain ℤ ℤ (gamma0CuspOrbitOfPoint N) x.val :=
  rfl

private theorem boundaryPush_invariant (N : ℕ) [NeZero N] (a : Gamma0Projective N) :
    (boundaryPush N).comp (cuspDegreeZeroRep (Gamma0Projective N) a) = boundaryPush N := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [LinearMap.comp_apply, boundaryPush_val, cuspDegreeZeroRep_val]
  have hfun : (gamma0CuspOrbitOfPoint N) ∘ maninCuspTranslate a.val =
      gamma0CuspOrbitOfPoint N := funext (boundaryOrbit_invariant N a)
  rw [← LinearMap.comp_apply, ← Finsupp.lmapDomain_comp, hfun]

/-- The cusp boundary on integral weight-two symbols, induced by passing
each cusp in a degree-zero divisor to its Γ₀(N) orbit. -/
@[no_expose] def weightTwoCuspBoundary (N : ℕ) [NeZero N] :
    WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] WeightTwoCuspBoundaryTarget N :=
  Representation.Coinvariants.lift _ (boundaryPush N) (boundaryPush_invariant N)

private theorem weightTwoCuspBoundary_mk (N : ℕ) [NeZero N] (x : CuspDegreeZero) :
    weightTwoCuspBoundary N
      (Representation.Coinvariants.mk (cuspDegreeZeroRep (Gamma0Projective N)) x) =
        boundaryPush N x := rfl

theorem weightTwoCuspBoundary_edge (N : ℕ) [NeZero N] (x y : ManinCusps) :
    (weightTwoCuspBoundary N (weightTwoCuspEdge N x y)).val =
      Finsupp.single (gamma0CuspOrbitOfPoint N y) 1 -
        Finsupp.single (gamma0CuspOrbitOfPoint N x) 1 := by
  rw [weightTwoCuspEdge_eq_mk, weightTwoCuspBoundary_mk]
  rw [map_sub]
  change (boundaryPush N (cuspDivisorFromInfty y)).val -
    (boundaryPush N (cuspDivisorFromInfty x)).val = _
  simp only [boundaryPush_val, cuspDivisorFromInfty_val, map_sub,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  abel

theorem weightTwoCuspBoundary_surjective (N : ℕ) [NeZero N] :
    Function.Surjective (weightTwoCuspBoundary N) := by
  let q := gamma0CuspOrbitOfPoint N
  let r := Function.surjInv (boundaryOrbit_surj N)
  have hr : q ∘ r = id := funext (Function.rightInverse_surjInv (boundaryOrbit_surj N))
  intro b
  let x := Finsupp.lmapDomain ℤ ℤ r b.val
  have hx : cuspDegree x = 0 := by
    change (cuspDegree.comp (Finsupp.lmapDomain ℤ ℤ r)) b.val = 0
    rw [cuspDegree_lmapDomain]
    exact b.property
  refine ⟨Representation.Coinvariants.mk _ ⟨x, hx⟩, ?_⟩
  rw [weightTwoCuspBoundary_mk]
  apply Subtype.ext
  rw [boundaryPush_val]
  change Finsupp.lmapDomain ℤ ℤ q (Finsupp.lmapDomain ℤ ℤ r b.val) = b.val
  rw [← LinearMap.comp_apply, ← Finsupp.lmapDomain_comp, hr, Finsupp.lmapDomain_id,
    LinearMap.id_apply]


private theorem boundaryOrbit_translation_of_eq (N : ℕ) [NeZero N] {x y : ManinCusps}
    (h : gamma0CuspOrbitOfPoint N x = gamma0CuspOrbitOfPoint N y) :
    ∃ a : Gamma0Projective N, maninCuspTranslate a.val y = x := by
  have ho := Quotient.exact h
  change MulAction.orbitRel (Gamma0 N : Subgroup (GL (Fin 2) ℝ))
    (cuspsSubMulAction (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) _ _ at ho
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at ho
  obtain ⟨⟨z,hz⟩,hxy⟩ := ho
  obtain ⟨g,hg,rfl⟩ := hz
  let a : Gamma0Projective N := ⟨projectiveModularQuotient g, ⟨g,hg,rfl⟩⟩
  refine ⟨a, Subtype.ext ?_⟩
  rw [show a.val = projectiveModularQuotient g from rfl, maninCuspTranslate_integral_val]
  exact congrArg Subtype.val hxy

/-- The sum of cusp-orbit basis vectors of the HNF images of a cusp point. -/
def cuspOrbitTracePoint (N n : ℕ) [NeZero N] (hn : 0 < n) (x : ManinCusps) :
    Gamma0Cusps N →₀ ℤ :=
  ∑ i, Finsupp.single (gamma0CuspOrbitOfPoint N (unramifiedHeckeCusp n hn i x)) 1

private theorem cuspOrbitTracePoint_invariant (N n : ℕ) [NeZero N] (hn : 0 < n)
    (hcop : Nat.Coprime N n) (a : Gamma0Projective N) (x : ManinCusps) :
    cuspOrbitTracePoint N n hn (maninCuspTranslate a.val x) = cuspOrbitTracePoint N n hn x := by
  unfold cuspOrbitTracePoint
  obtain ⟨σ,hσ⟩ := unramifiedHeckeCusp_translate_perm N n hn hcop a
  calc
    (∑ i, Finsupp.single
        (gamma0CuspOrbitOfPoint N (unramifiedHeckeCusp n hn i (maninCuspTranslate a.val x))) (1 : ℤ)) =
      ∑ i, Finsupp.single
        (gamma0CuspOrbitOfPoint N (unramifiedHeckeCusp n hn (σ i) x)) 1 := by
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨z,hz⟩ := hσ i
      rw [hz x, boundaryOrbit_invariant N z]
    _ = _ := Equiv.sum_comp σ (fun i => Finsupp.single
      (gamma0CuspOrbitOfPoint N (unramifiedHeckeCusp n hn i x)) 1)

private theorem cuspOrbitTracePoint_eq_of_orbit_eq (N n : ℕ) [NeZero N] (hn : 0 < n)
    (hcop : Nat.Coprime N n) {x y : ManinCusps}
    (h : gamma0CuspOrbitOfPoint N x = gamma0CuspOrbitOfPoint N y) :
    cuspOrbitTracePoint N n hn x = cuspOrbitTracePoint N n hn y := by
  obtain ⟨a,he⟩ := boundaryOrbit_translation_of_eq N h
  rw [← he, cuspOrbitTracePoint_invariant N n hn hcop a y]

/-- The integral Hecke trace on all cusp-orbit divisors. -/
@[no_expose] def cuspOrbitHecke (N n : ℕ) [NeZero N] (hn : 0 < n) (_hcop : Nat.Coprime N n) :
    Module.End ℤ (Gamma0Cusps N →₀ ℤ) :=
  Finsupp.linearCombination ℤ
    (cuspOrbitTracePoint N n hn ∘ Function.surjInv (boundaryOrbit_surj N))

/-- Under the good-level hypothesis the trace can be computed using any
representative of the orbit in its input. -/
theorem cuspOrbitHecke_single (N n : ℕ) [NeZero N] (hn : 0 < n)
    (hcop : Nat.Coprime N n) (x : ManinCusps) (c : ℤ) :
    cuspOrbitHecke N n hn hcop (Finsupp.single (gamma0CuspOrbitOfPoint N x) c) =
      c • cuspOrbitTracePoint N n hn x := by
  rw [cuspOrbitHecke, Finsupp.linearCombination_single]
  congr 1
  apply cuspOrbitTracePoint_eq_of_orbit_eq N n hn hcop
  exact Function.rightInverse_surjInv (boundaryOrbit_surj N) (gamma0CuspOrbitOfPoint N x)

private theorem cuspOrbitHecke_degree (N n : ℕ) [NeZero N] (hn : 0 < n)
    (hcop : Nat.Coprime N n) :
    cuspDegree.comp (cuspOrbitHecke N n hn hcop) =
      (Fintype.card (UnramifiedHeckeIndex n)) • cuspDegree := by
  apply Finsupp.lhom_ext
  intro y c
  obtain ⟨x,rfl⟩ := boundaryOrbit_surj N y
  rw [LinearMap.comp_apply, cuspOrbitHecke_single N n hn hcop]
  simp [cuspOrbitTracePoint, cuspDegree, Finsupp.linearCombination_single, mul_comm]

/-- The unramified Hecke operator on degree-zero cusp-orbit divisors. -/
@[no_expose] def weightTwoBoundaryHecke (N n : ℕ) [NeZero N] (hn : 0 < n) (hcop : Nat.Coprime N n) :
    Module.End ℤ (WeightTwoCuspBoundaryTarget N) :=
  (cuspOrbitHecke N n hn hcop).restrict (by
    intro x hx
    change (cuspDegree.comp (cuspOrbitHecke N n hn hcop)) x = 0
    rw [cuspOrbitHecke_degree N n hn hcop]
    change (Fintype.card (UnramifiedHeckeIndex n)) • cuspDegree x = 0
    rw [show cuspDegree x = 0 from hx, smul_zero])

/-- The degree-zero boundary action is the restriction of the action on all cusp divisors. -/
theorem weightTwoBoundaryHecke_val (N n : ℕ) [NeZero N] (hn : 0 < n)
    (hcop : Nat.Coprime N n) (x : WeightTwoCuspBoundaryTarget N) :
    (weightTwoBoundaryHecke N n hn hcop x).val = cuspOrbitHecke N n hn hcop x.val := by
  unfold weightTwoBoundaryHecke
  rfl

/-- The integral cusp boundary commutes with every unramified Hecke action. -/
theorem weightTwoCuspBoundary_hecke (N n : ℕ) [NeZero N] (hn : 0 < n) (hcop : Nat.Coprime N n) :
    (weightTwoCuspBoundary N).comp (weightTwoHecke N n hn hcop) =
      (weightTwoBoundaryHecke N n hn hcop).comp (weightTwoCuspBoundary N) := by
  apply weightTwoCuspEdges_ext N
  intro x y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, weightTwoHecke_edge, map_sum]
  apply Subtype.ext
  change (WeightTwoCuspBoundaryTarget N).subtype
      (∑ i, weightTwoCuspBoundary N (weightTwoCuspEdge N
        (unramifiedHeckeCusp n hn i x) (unramifiedHeckeCusp n hn i y))) = _
  rw [map_sum, weightTwoBoundaryHecke_val, weightTwoCuspBoundary_edge, map_sub,
    cuspOrbitHecke_single N n hn hcop, cuspOrbitHecke_single N n hn hcop]
  simp only [Submodule.subtype_apply, weightTwoCuspBoundary_edge, one_smul,
    cuspOrbitTracePoint, Finset.sum_sub_distrib]

/-- The cuspidal weight-two integral coinvariants are the kernel of the
boundary to degree-zero divisors on the cusp quotient. This is the kernel
before removing the ambient torsion. -/
abbrev WeightTwoCuspidal (N : ℕ) [NeZero N] := (weightTwoCuspBoundary N).ker

/-- The integral cuspidal symbols, all symbols, and degree-zero cusp
divisors form the classical short exact sequence. -/
theorem weightTwoCuspBoundary_shortExact (N : ℕ) [NeZero N] :
    Function.Injective (WeightTwoCuspidal N).subtype ∧
      Function.Exact (WeightTwoCuspidal N).subtype (weightTwoCuspBoundary N) ∧
      Function.Surjective (weightTwoCuspBoundary N) :=
  ⟨Subtype.val_injective, LinearMap.exact_subtype_ker_map _, weightTwoCuspBoundary_surjective N⟩

/-- The unramified Hecke actions restrict to the actual cuspidal submodule. -/
@[no_expose] def weightTwoCuspidalHecke (N n : ℕ) [NeZero N] (hn : 0 < n) (hcop : Nat.Coprime N n) :
    Module.End ℤ (WeightTwoCuspidal N) :=
  (weightTwoHecke N n hn hcop).restrict (by
    intro x hx
    change ((weightTwoCuspBoundary N).comp (weightTwoHecke N n hn hcop)) x = 0
    rw [weightTwoCuspBoundary_hecke N n hn hcop]
    change weightTwoBoundaryHecke N n hn hcop (weightTwoCuspBoundary N x) = 0
    rw [show weightTwoCuspBoundary N x = 0 from hx, map_zero])

/-- The action on cuspidal symbols agrees with the ambient action. -/
theorem weightTwoCuspidalHecke_val (N n : ℕ) [NeZero N] (hn : 0 < n)
    (hcop : Nat.Coprime N n) (x : WeightTwoCuspidal N) :
    (weightTwoCuspidalHecke N n hn hcop x).val = weightTwoHecke N n hn hcop x.val := by
  unfold weightTwoCuspidalHecke
  rfl


private theorem boundaryOrbit_integral_cusp (N : ℕ) [NeZero N] (g : SL(2, ℤ)) :
    gamma0CuspOrbitOfPoint N (maninCuspAt (projectiveModularQuotient g)) = gamma0Cusp N g := by
  rw [← gamma0CuspOrbitOfPoint_matrix N g]
  exact congrArg (gamma0CuspOrbitOfPoint N) (Subtype.ext (maninCuspAt_integral_val g))

private theorem integral_cusp_fraction {a d : ℤ} (g : SL(2, ℤ))
    (ha : g 0 0 = a) (hd : g 1 0 = d) (hd0 : d ≠ 0) :
    (maninCuspAt (projectiveModularQuotient g)).val = (((a : ℝ) / (d : ℝ)) : OnePoint ℝ) := by
  rw [maninCuspAt_integral_val]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  simp [OnePoint.smul_infty_eq_ite, ha, hd, hdR]

private def boundaryLabelUnit (N n : ℕ) (hcop : Nat.Coprime N n)
    (d : Gamma0CuspDivisor N) (r : ℕ) (hr : r ∣ n) :
    (ZMod (gamma0CuspLabelModulus N d.val))ˣ :=
  ZMod.unitOfCoprime r ((hcop.symm.coprime_dvd_left hr).coprime_dvd_right
    ((Nat.gcd_dvd_left _ _).trans (Nat.mem_divisors.mp d.property).1))

/-- The numerator label is multiplied by r²/n in its residue-unit group. -/
@[no_expose] def boundaryRotateUnit (N n : ℕ) (hcop : Nat.Coprime N n) (d : Gamma0CuspDivisor N)
    (u : (ZMod (gamma0CuspLabelModulus N d.val))ˣ) (r : ℕ) (hr : r ∣ n) :
    (ZMod (gamma0CuspLabelModulus N d.val))ˣ :=
  (boundaryLabelUnit N n hcop d r hr)^2 * (boundaryLabelUnit N n hcop d n dvd_rfl)⁻¹ * u

/-- The rotation multiplies by r²/n in the residue-unit group, with
no division by a potentially nonunit label. -/
theorem boundaryRotateUnit_spec (N n : ℕ) (hcop : Nat.Coprime N n) (d : Gamma0CuspDivisor N)
    (u : (ZMod (gamma0CuspLabelModulus N d.val))ˣ) (r : ℕ) (hr : r ∣ n) :
    (boundaryRotateUnit N n hcop d u r hr : ZMod (gamma0CuspLabelModulus N d.val)) * n =
      (r : ZMod (gamma0CuspLabelModulus N d.val))^2 *
        (u : ZMod (gamma0CuspLabelModulus N d.val)) := by
  let R := boundaryLabelUnit N n hcop d r hr
  let U := boundaryLabelUnit N n hcop d n dvd_rfl
  have h : (R^2 * U⁻¹ * u) * U = R^2 * u := calc
    _ = (U⁻¹*U)*(R^2*u) := by ac_rfl
    _ = _ := by simp
  simpa [boundaryRotateUnit, boundaryLabelUnit, R, U] using
    congrArg (fun v : (ZMod (gamma0CuspLabelModulus N d.val))ˣ =>
      (v : ZMod (gamma0CuspLabelModulus N d.val))) h

private theorem boundaryRotateUnit_mul_content_sq (N n : ℕ) (hcop : Nat.Coprime N n)
    (d : Gamma0CuspDivisor N) (u : (ZMod (gamma0CuspLabelModulus N d.val))ˣ)
    (g : ℕ) (hg : g ∣ n) :
    (boundaryRotateUnit N n hcop d u (n/g) (Nat.div_dvd_of_dvd hg) :
      ZMod (gamma0CuspLabelModulus N d.val)) * (g : ZMod (gamma0CuspLabelModulus N d.val))^2 =
      (n : ZMod (gamma0CuspLabelModulus N d.val)) * (u : ZMod (gamma0CuspLabelModulus N d.val)) := by
  let rU := boundaryLabelUnit N n hcop d (n/g) (Nat.div_dvd_of_dvd hg)
  let gU := boundaryLabelUnit N n hcop d g hg
  let nU := boundaryLabelUnit N n hcop d n dvd_rfl
  have hrg : rU * gU = nU := by
    apply Units.ext
    simp only [rU, gU, nU, boundaryLabelUnit, Units.val_mul, ZMod.coe_unitOfCoprime]
    rw [← Nat.cast_mul, Nat.div_mul_cancel hg]
  have h : (rU^2 * nU⁻¹ * u) * gU^2 = nU * u := calc
    _ = (rU*gU)^2 * nU⁻¹ * u := by rw [mul_pow]; ac_rfl
    _ = _ := by
      rw [hrg, pow_two]
      calc
        _ = nU * (nU*nU⁻¹) * u := by ac_rfl
        _ = _ := by simp
  simpa [boundaryRotateUnit, boundaryLabelUnit, rU, gU, nU] using
    congrArg (fun v : (ZMod (gamma0CuspLabelModulus N d.val))ˣ =>
      (v : ZMod (gamma0CuspLabelModulus N d.val))) h

private theorem boundaryHnf_label (N n : ℕ) [NeZero N] (hn : 0 < n)
    (hcop : Nat.Coprime N n) (d : Gamma0CuspDivisor N)
    (u : (ZMod (gamma0CuspLabelModulus N d.val))ˣ) (a : ℕ)
    (ha : Nat.Coprime a d.val) (hu : (u : ZMod (gamma0CuspLabelModulus N d.val)) = (a : ℕ))
    (g : SL(2, ℤ)) (ha0 : g 0 0 = (a : ℤ)) (hd0 : g 1 0 = (d.val : ℤ))
    (i : UnramifiedHeckeIndex n) :
    gamma0CuspEquiv N (gamma0CuspOrbitOfPoint N
      (unramifiedHeckeCusp n hn i (maninCuspAt (projectiveModularQuotient g)))) =
        ⟨d, boundaryRotateUnit N n hcop d u (n / boundaryContent n d.val a i)
          (Nat.div_dvd_of_dvd (boundaryContent_dvd n d.val a i))⟩ := by
  let e := i.1.val
  let A := (n/e)*a+i.2.val*d.val
  let G := boundaryContent n d.val a i
  let D := d.val*(e/G)
  have he := Nat.pos_of_mem_divisors i.1.property
  have hen : e ∣ n := (Nat.mem_divisors.mp i.1.property).1
  have hdN := (Nat.mem_divisors.mp d.property).1
  have hd := Nat.pos_of_dvd_of_pos hdN (NeZero.pos N)
  have hG : G ∣ n := boundaryContent_dvd n d.val a i
  have hGe : G ∣ e := Nat.gcd_dvd_left e A
  have hDG : 0 < D := mul_pos hd (Nat.div_pos (Nat.le_of_dvd he hGe)
    (Nat.gcd_pos_of_pos_left A he))
  have hdZ : (d.val : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hDZ : (D : ℤ) ≠ 0 := by exact_mod_cast hDG.ne'
  have hdR : (d.val : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hDG.ne'
  have hdenR : ((d.val*e : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hd he).ne'
  obtain ⟨hprim, hden, hcross⟩ := primitiveBoundaryFraction (b := i.2.val)
    he hcop.symm hen hdN ha
  change Nat.Coprime (A/G) D at hprim
  obtain ⟨z, hz0, hz1⟩ := hprim.isCoprime.exists_SL2_col 0
  have hfraction :
      (((n/e : ℕ) : ℝ)*((a : ℝ)/d.val)+i.2.val)/(e : ℝ) =
        ((A/G : ℕ) : ℝ)/(D : ℝ) := calc
    _ = (A : ℝ)/((d.val*e : ℕ) : ℝ) := by
      simp only [A, Nat.cast_add, Nat.cast_mul]
      field_simp [hdR, heR]
    _ = _ := (div_eq_div_iff hdenR hDR).2 (by exact_mod_cast hcross.symm)
  have hpoint :
      unramifiedHeckeCusp n hn i (maninCuspAt (projectiveModularQuotient g)) =
        maninCuspAt (projectiveModularQuotient z) := by
    apply Subtype.ext
    rw [unramifiedHeckeCusp_val, integral_cusp_fraction g ha0 hd0 hdZ,
      integral_cusp_fraction z hz0 hz1 hDZ]
    simpa only [OnePoint.map_some, Int.cast_natCast, e, A, G, D, boundaryContent] using
      congrArg (fun r : ℝ => (r : OnePoint ℝ)) hfraction
  rw [hpoint, boundaryOrbit_integral_cusp]
  obtain ⟨d',v,hd',hlabel,hv⟩ := gamma0CuspEquiv_label N z
  have hDd : d'.val = d.val := by
    rw [hd', gamma0MatrixDenom, hz1, Int.gcd_natCast_natCast]
    exact hden
  have hdEq : d' = d := Subtype.ext hDd
  subst d'
  rw [hlabel]
  have hZd : (D : ℤ)/(d.val : ℤ) = ((e/G : ℕ) : ℤ) := by
    simp only [D, Nat.cast_mul, Int.mul_ediv_cancel_left _ hdZ]
  have hv' : (v : ZMod (gamma0CuspLabelModulus N d.val)) =
      ((A/G : ℕ) : ZMod (gamma0CuspLabelModulus N d.val)) *
        ((e/G : ℕ) : ZMod (gamma0CuspLabelModulus N d.val)) := by
    rw [hv, hz0, hz1, hZd, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  have hGunit : IsUnit ((G : ZMod (gamma0CuspLabelModulus N d.val))^2) := by
    simpa only [boundaryLabelUnit, ZMod.coe_unitOfCoprime] using
      ((boundaryLabelUnit N n hcop d G hG).isUnit.pow 2)
  suffices hunit : v = boundaryRotateUnit N n hcop d u (n/G) (Nat.div_dvd_of_dvd hG) from
    congrArg (fun q : (ZMod (gamma0CuspLabelModulus N d.val))ˣ =>
      (⟨d,q⟩ : Gamma0CuspLabels N)) hunit
  apply Units.ext
  apply hGunit.mul_right_cancel
  let t := gamma0CuspLabelModulus N d.val
  have h0 : ((A/G : ℕ) : ZMod t) * ((e/G : ℕ) : ZMod t) * (G : ZMod t)^2 =
      (a : ZMod t)*n := by
    simpa only [e, A, G, boundaryContent] using
      (boundaryLabel_mul_gcd_sq (t := t) (a := a) (b := i.2.val) hen
        (Nat.gcd_dvd_left d.val (N/d.val)))
  calc
    (v : ZMod t) * (G : ZMod t)^2 = _ :=
      congrArg (fun z : ZMod t => z * (G : ZMod t)^2) hv'
    _ = (a : ZMod t)*n := h0
    _ = (n : ZMod t)*(u : ZMod t) := by rw [hu, mul_comm]
    _ = _ := (boundaryRotateUnit_mul_content_sq N n hcop d u G hG).symm

/-- The complete unramified Hecke formula on the genuine integral cusp
orbits. The denominator layer is fixed, and each divisor r acts on its
unit label by multiplication by r²/n, with coefficient r. -/
theorem cuspOrbitHecke_closed (N n : ℕ) [NeZero N] (hn : 0 < n)
    (hcop : Nat.Coprime N n) (d : Gamma0CuspDivisor N)
    (u : (ZMod (gamma0CuspLabelModulus N d.val))ˣ) :
    cuspOrbitHecke N n hn hcop (Finsupp.single ((gamma0CuspEquiv N).symm ⟨d,u⟩) 1) =
      ∑ r ∈ n.divisors.attach, r.val • Finsupp.single
        ((gamma0CuspEquiv N).symm ⟨d, boundaryRotateUnit N n hcop d u r.val
          (Nat.mem_divisors.mp r.property).1⟩) 1 := by
  obtain ⟨a,_,ha,hu,g,hg0,hg1,hc⟩ := gamma0CuspEquiv_exists_normalized N d u
  rw [← hc, ← boundaryOrbit_integral_cusp N g, cuspOrbitHecke_single N n hn hcop, one_smul]
  let rot (r : ℕ) : Gamma0Cusps N →₀ ℤ :=
    if hr : r ∣ n then Finsupp.single
      ((gamma0CuspEquiv N).symm ⟨d,boundaryRotateUnit N n hcop d u r hr⟩) 1 else 0
  have hsum : cuspOrbitTracePoint N n hn (maninCuspAt (projectiveModularQuotient g)) =
      ∑ i : UnramifiedHeckeIndex n, rot (n / boundaryContent n d.val a i) := by
    unfold cuspOrbitTracePoint
    apply Finset.sum_congr rfl
    intro i _
    have hr := Nat.div_dvd_of_dvd (boundaryContent_dvd n d.val a i)
    have h := boundaryHnf_label N n hn hcop d u a ha hu g hg0 hg1 i
    have h' := congrArg (gamma0CuspEquiv N).symm h
    simp only [Equiv.symm_apply_apply] at h'
    rw [h']
    dsimp only [rot]
    rw [dite_eq_left hr]
  rw [hsum, boundary_sum_by_content n d.val a hn
    (hcop.coprime_dvd_left (Nat.mem_divisors.mp d.property).1) (fun g => rot (n/g))]
  have hdiv := Nat.sum_div_divisors n (fun r => r • rot r)
  change (∑ g ∈ n.divisors, (fun r => r • rot r) (n/g)) = _
  rw [hdiv]
  have hattach := Finset.sum_attach n.divisors (fun r => r • rot r)
  rw [← hattach]
  apply Finset.sum_congr rfl
  intro r _
  simp only [rot, dite_eq_left (Nat.mem_divisors.mp r.property).1]

#print axioms weightTwoCuspBoundary_shortExact
#print axioms weightTwoCuspBoundary_hecke
#print axioms cuspOrbitHecke_closed

end

end TruthMines.Core.NumberTheory.EllipticArithmetic
