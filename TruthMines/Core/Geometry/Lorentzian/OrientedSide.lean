module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Topology.UnitInterval
/-!
# Oriented sides of a marked spacelike hypersurface

Oriented transverse coordinates give compatible positive and negative side germs.
A curve locally increasing in those coordinates crosses the glued zero side at
most once: this requires neither a global time coordinate nor an achronality axiom.
-/
@[expose] public section
open Set Filter
open scoped Topology
namespace TruthMines.Core.Geometry.Lorentzian.CausalCurve
noncomputable section
set_option autoImplicit false

/-- A transverse coordinate with positive time derivative and the same marked
zero slice determines the same positive and negative sides, as ambient germs.
The comparison is uniform also in the tangential variable. -/
theorem time_side_germ {X : Type*} [TopologicalSpace X] (p : X)
    (f : ℝ × X → ℝ) (zero : ∀ᶠ x in 𝓝 p, f (0,x) = 0)
    (der : ∀ᶠ z in 𝓝 ((0 : ℝ),p), ∃ v, HasDerivAt (fun t => f (t,z.2)) v z.1 ∧ 0 < v) :
    (fun z => SignType.sign (f z)) =ᶠ[𝓝 ((0 : ℝ),p)] (fun z => SignType.sign z.1) := by
  obtain ⟨T,nt,W,nw,tw⟩ := mem_nhds_prod_iff.1 der
  obtain ⟨l,r,⟨hl,hr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.1 nt
  have oz : (0 : ℝ) ∈ Ioo l r := ⟨hl,hr⟩
  have large : Ioo l r ×ˢ (W ∩ {x | f (0,x) = 0}) ∈ 𝓝 ((0 : ℝ),p) :=
    prod_mem_nhds (isOpen_Ioo.mem_nhds oz) (inter_mem nw zero)
  filter_upwards [large] with z hz
  have mono : StrictMonoOn (fun t => f (t,z.2)) (Ioo l r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo l r)
    · intro t ht
      obtain ⟨v,d,_⟩ := tw (show (t,z.2) ∈ T ×ˢ W from ⟨sub ht,hz.2.1⟩)
      exact d.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨v,d,hv⟩ := tw (show (t,z.2) ∈ T ×ˢ W from ⟨sub (interior_subset ht),hz.2.1⟩)
      exact d.deriv.symm ▸ hv
  have fv : f (0,z.2) = 0 := hz.2.2
  rcases lt_trichotomy z.1 0 with neg|eq|pos
  · exact (sign_neg (fv ▸ mono hz.1 oz neg : f z < (0 : ℝ))).trans (sign_neg neg).symm
  · change SignType.sign (f (z.1,z.2)) = SignType.sign z.1
    rw [eq,fv]
  · exact (sign_pos (fv ▸ mono oz hz.1 pos : (0 : ℝ) < f z)).trans (sign_pos pos).symm

/-- An interval map that is (possibly non-strictly) ordered on each member
of an open cover is ordered globally. No continuity of the output map is
required; this is important for the discrete positive/zero/negative sides. -/
theorem monotoneOn_of_open_local_cover {Z : Type*} [Preorder Z] {J : Set ℝ}
    (ord : OrdConnected J) (f : ℝ → Z)
    (hloc : ∀ s ∈ J, ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧ MonotoneOn f U) : MonotoneOn f J := by
  classical
  intro a ha b hb ab
  let B := Icc a b
  choose U op pt mono using fun x : B => hloc x.1 (ord.out ha hb x.2)
  let c (x : B) : Set B := Subtype.val ⁻¹' U x
  have oc (i : B) : IsOpen (c i) := (op _).preimage continuous_subtype_val
  have cover : univ ⊆ ⋃ i, c i := fun x _ => mem_iUnion.2 ⟨x,pt x⟩
  obtain ⟨t,t0,mt,⟨k,tk⟩,pieces⟩ := exists_monotone_Icc_subset_open_cover_Icc ab oc cover
  have chain : ∀ n, f (t n).1 ≤ f (t (n+1)).1 := by
    intro n
    have tn := mt (Nat.le_succ n)
    obtain ⟨i,left⟩ := pieces n
    exact mono i (left ⟨le_rfl,tn⟩) (left ⟨tn,le_rfl⟩) tn
  have bound : f (t 0).1 ≤ f (t k).1 := (monotone_nat_of_le_succ chain) (Nat.zero_le k)
  simpa only [t0,tk k le_rfl] using bound

/-- A smooth future curve has at most one marked crossing if its glued side
label is locally the sign of a strictly increasing real coordinate. This only
uses local time orientations, not a global time function or assumed
achronality. -/
theorem unique_zero_of_local_increasing_side {J : Set ℝ}
    (ord : OrdConnected J) (side : ℝ → SignType)
    (localTime : ∀ a ∈ J, ∃ U : Set ℝ, IsOpen U ∧ a ∈ U ∧ U ⊆ J ∧
      ∃ t : ℝ → ℝ, StrictMonoOn t U ∧ ∀ s ∈ U, side s = SignType.sign (t s)) :
    ∀ a ∈ J, ∀ b ∈ J, side a = 0 → side b = 0 → a = b := by
  have mono : MonotoneOn side J := monotoneOn_of_open_local_cover ord side (by
    intro a ha
    obtain ⟨U,ou,au,_,t,mt,eq⟩ := localTime a ha
    refine ⟨U,ou,au,?_⟩
    intro x hx y hy xy
    rw [eq x hx,eq y hy]
    exact SignType.sign.monotone (mt.monotoneOn hx hy xy))
  have impossible (a b : ℝ) (ha : a ∈ J) (hb : b ∈ J) (ab : a < b)
      (za : side a = 0) (zb : side b = 0) : False := by
    obtain ⟨U,ou,au,uj,t,mt,eq⟩ := localTime a ha
    have zero : t a = 0 := sign_eq_zero_iff.1 ((eq a au).symm.trans za)
    have large : U ∩ Iio b ∈ 𝓝 a := inter_mem (ou.mem_nhds au) (isOpen_Iio.mem_nhds ab)
    obtain ⟨l,r,⟨la,ar⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.1 large
    obtain ⟨c,ac,cr⟩ := exists_between ar
    have hc := sub (show c ∈ Ioo l r from ⟨la.trans ac,cr⟩)
    have pos : 0 < t c := zero ▸ mt au hc.1 ac
    have sidec : side c = 1 := (eq c hc.1).trans (sign_pos pos)
    have le := mono (uj hc.1) hb hc.2.le
    rw [sidec,zb] at le
    exact (by decide : ¬ (1 : SignType) ≤ 0) le
  intro a ha b hb za zb
  rcases lt_trichotomy a b with ab|ab|ba
  · exact (impossible a b ha hb ab za zb).elim
  · exact ab
  · exact (impossible b a hb ha ba zb za).elim

end
end TruthMines.Core.Geometry.Lorentzian.CausalCurve
