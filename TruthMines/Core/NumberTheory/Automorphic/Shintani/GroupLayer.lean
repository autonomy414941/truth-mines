module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.End
public import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.GroupAction.FixedPoints

/-!
# The conjugacy step in the Shintani norm correspondence

The group-theoretic proof uses two Lang surjections. A later concrete
module proves both on the actual general linear group over the algebraic
closure of a finite residue field.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

variable {G : Type*} [Group G]

/-- The actual subgroup of fixed elements of an automorphism. -/
abbrev fixedGroup (F : MulAut G) : Subgroup G :=
  F.toMonoidHom.eqLocus (MonoidHom.id G)

namespace Order

/-- For a full period, every group element belongs to the genuine fixed
subgroup. The order-counting and adelic constructions use this same map. -/
def orderPeriodPoint (F : MulAut G) (d : ℕ) (hF : F ^ d = 1) (x : G) :
    fixedGroup (F ^ d) :=
  ⟨x,by change (F ^ d) x = x; rw [hF]; rfl⟩

end Order

/-- Iterate a fixed point using Mathlib's group-action fixed-point lemma. -/
theorem apply_pow_of_fixed (F : MulAut G) {a : G} (h : F a = a) (m : ℕ) :
    (F ^ m) a = a := by
  have h' := MulAction.mem_fixedBy_zpow (show a ∈ MulAction.fixedBy G F from h) (m : ℤ)
  change (F ^ (m : ℤ)) a = a at h'
  rwa [zpow_natCast] at h'

theorem commute_pow_apply (F : MulAut G) (m : ℕ) (a : G) :
    F ((F ^ m) a) = (F ^ m) (F a) :=
  congrArg (fun b : MulAut G ↦ b a) ((Commute.refl F).pow_right m).eq

/-- Convention: a twisted change of representative is
`x ↦ u⁻¹ * x * F u`, with both points and the conjugating element
fixed by the extension Frobenius. -/
def TwistedRelated (F : MulAut G) (m : ℕ) (x y : fixedGroup (F ^ m)) : Prop :=
  ∃ u : fixedGroup (F ^ m), (u : G)⁻¹ * (x : G) * F u = (y : G)

def twistedSetoid (F : MulAut G) (m : ℕ) : Setoid (fixedGroup (F ^ m)) where
  r := TwistedRelated F m
  iseqv := by
    constructor
    · intro x
      exact ⟨1, by simp⟩
    · rintro x y ⟨u, hu⟩
      refine ⟨u⁻¹, ?_⟩
      change ((u : G)⁻¹)⁻¹ * (y : G) * F ((u : G)⁻¹) = (x : G)
      rw [← hu, map_inv]
      group
    · rintro x y z ⟨u, hu⟩ ⟨v, hv⟩
      refine ⟨u * v, ?_⟩
      change ((u : G) * (v : G))⁻¹ * (x : G) * F ((u : G) * (v : G)) = (z : G)
      rw [← hv, ← hu, map_mul]
      group

/-- Product of the successive Frobenius images in the source. -/
def twistedNorm (F : MulAut G) : ℕ → G → G
  | 0, _ => 1
  | n + 1, x => twistedNorm F n x * (F ^ n) x

theorem mulAut_pow_map_intertwining {G' : Type*} [Group G'] (F : MulAut G) (F' : MulAut G') (r : G →* G')
    (hr : ∀ x, r (F x) = F' (r x)) (d : ℕ) (x : G) :
    r ((F ^ d) x) = (F' ^ d) (r x) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, hr, ih]

/-- Every homomorphism intertwining the automorphisms also
intertwines their ordered norm products. -/
theorem twistedNorm_map_intertwining {H : Type*} [Group H] (i : G →* H)
    (F : MulAut G) (E : MulAut H) (hi : ∀ x : G, i (F x) = E (i x)) (m : ℕ) (x : G) :
    i (twistedNorm F m x) = twistedNorm E m (i x) := by
  induction m with
  | zero => simp [twistedNorm]
  | succ m hm =>
    rw [twistedNorm, twistedNorm, map_mul, hm, mulAut_pow_map_intertwining F E i hi]

/-- Twisted conjugation telescopes in the ordered norm. -/
theorem orderedNorm_twisted_conjugate (F : MulAut G) (a x : G) (m : ℕ) :
    twistedNorm F m (a⁻¹ * x * F a) = a⁻¹ * twistedNorm F m x * (F ^ m) a := by
  induction m with
  | zero => simp [twistedNorm]
  | succ m ih =>
    rw [twistedNorm, twistedNorm, ih]
    simp only [map_mul, map_inv]
    have hp : (F ^ m) (F a) = (F ^ (m + 1)) a := by rw [pow_succ, MulAut.mul_apply]
    rw [hp]
    group

/-- Twisted-related points have ordinary conjugate ordered norms. -/
theorem norm_isConj_of_related (F : MulAut G) (d : ℕ)
    {x y : fixedGroup (F ^ d)} (hxy : TwistedRelated F d x y) :
    IsConj (twistedNorm F d (x : G)) (twistedNorm F d (y : G)) := by
  obtain ⟨a, ha⟩ := hxy
  apply isConj_iff.mpr
  refine ⟨(a : G)⁻¹, ?_⟩
  have hap : (F ^ d) (a : G) = a := a.property
  rw [← ha, orderedNorm_twisted_conjugate, hap, inv_inv]

/-- Rotation of the ordered cyclic product, also in a noncommutative group. -/
theorem cyclicNorm_rotate (F : MulAut G) (d : ℕ) (x : G) :
    x * F (twistedNorm F d x) = twistedNorm F d x * (F ^ d) x := by
  induction d with
  | zero => simp [twistedNorm]
  | succ d ih =>
    change x * F (twistedNorm F d x * (F ^ d) x) =
      (twistedNorm F d x * (F ^ d) x) * (F ^ (d+1)) x
    rw [map_mul, ← mul_assoc, ih, pow_succ', MulAut.mul_apply]

theorem pow_apply_of_lang_equation (F : MulAut G) {a x : G} (ha : F a = a * x) (m : ℕ) :
    (F ^ m) a = a * twistedNorm F m x := by
  induction m with
  | zero => simp [twistedNorm]
  | succ m hm =>
    rw [pow_succ, MulAut.mul_apply, ha, map_mul, hm, twistedNorm, mul_assoc]

/-- The norm in a Lang trivialization is conjugate to the actual
Frobenius product in the extension group. -/
theorem norm_of_lang_equation (F : MulAut G) {a x : G} (ha : F a = a * x) (m : ℕ) :
    (F ^ m) a * a⁻¹ = a * twistedNorm F m x * a⁻¹ := by
  rw [pow_apply_of_lang_equation F ha m]

/-- With the genuine Lang equation for an extension point, the norm
representative lies in the base fixed group. -/
def normRepresentative (F : MulAut G) (m : ℕ) (x : fixedGroup (F ^ m)) (a : G)
    (ha : F a = a * x) : fixedGroup F :=
  ⟨(F ^ m) a * a⁻¹, by
    change F ((F ^ m) a * a⁻¹) = (F ^ m) a * a⁻¹
    rw [map_mul, map_inv, commute_pow_apply, ha, map_mul,
      show (F ^ m) (x : G) = x from x.property]
    group⟩

theorem related_iff_isConj_norm
    (F : MulAut G) (m : ℕ) {x y : fixedGroup (F ^ m)} {a b : G}
    (ha : F a = a * x) (hb : F b = b * y) :
    TwistedRelated F m x y ↔
      IsConj (normRepresentative F m x a ha) (normRepresentative F m y b hb) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨u, hu⟩
    have huF : (F ^ m) (u : G) = u := u.property
    let c := b * (a * (u : G))⁻¹
    have hc : F c = c := by
      dsimp only [c]
      rw [map_mul, map_inv, map_mul, ha, hb, ← hu]
      group
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    change c * ((F ^ m) a * a⁻¹) * c⁻¹ = (F ^ m) b * b⁻¹
    have he : b = c * a * (u : G) := by
      dsimp only [c]
      group
    calc
      c * ((F ^ m) a * a⁻¹) * c⁻¹ =
          (F ^ m) (c * a * (u : G)) * (c * a * (u : G))⁻¹ := by
        rw [map_mul, map_mul, apply_pow_of_fixed F hc m, huF]
        group
      _ = _ := congrArg (fun d : G ↦ (F ^ m) d * d⁻¹) he.symm
  · rintro ⟨c, hc⟩
    have hcF : F (c : G) = c := c.property
    have hf : (F ^ m) (c : G) = c := apply_pow_of_fixed F hcF m
    have hcb : (F ^ m) b = (c : G) * ((F ^ m) a * a⁻¹) * (c : G)⁻¹ * b := by
      have hcv : (c : G) * ((F ^ m) a * a⁻¹) * (c : G)⁻¹ = (F ^ m) b * b⁻¹ :=
        congrArg Subtype.val hc
      rw [hcv]
      group
    let u := a⁻¹ * (c : G)⁻¹ * b
    have hu : (F ^ m) u = u := by
      dsimp only [u]
      rw [map_mul, map_mul, map_inv, map_inv, hf, hcb]
      group
    refine ⟨⟨u, hu⟩, ?_⟩
    change u⁻¹ * (x : G) * F u = (y : G)
    dsimp only [u]
    rw [map_mul, map_mul, map_inv, map_inv, ha, hb, hcF]
    group

noncomputable section

/-- The base conjugacy class associated to an extension point. -/
def normClass (F : MulAut G) (m : ℕ)
    (h : ∀ x : G, ∃ a : G, F a = a * x) (x : fixedGroup (F ^ m)) :
    ConjClasses (fixedGroup F) :=
  ConjClasses.mk (normRepresentative F m x (h x).choose (h x).choose_spec)

theorem normClass_eq_iff (F : MulAut G) (m : ℕ)
    (h : ∀ x : G, ∃ a : G, F a = a * x) (x y : fixedGroup (F ^ m)) :
    normClass F m h x = normClass F m h y ↔ TwistedRelated F m x y :=
  ConjClasses.mk_eq_mk_iff_isConj.trans
    (related_iff_isConj_norm F m (h x).choose_spec (h y).choose_spec).symm

/-- The finite-field group proof reduces to the two indicated Lang
equations; the finite-field instance discharges them. -/
def normEquivOfLang (F : MulAut G) (m : ℕ)
    (h : ∀ x : G, ∃ a : G, F a = a * x)
    (hm : ∀ y : G, ∃ a : G, (F ^ m) a = y * a) :
    Quotient (twistedSetoid F m) ≃ ConjClasses (fixedGroup F) := by
  let f : Quotient (twistedSetoid F m) → ConjClasses (fixedGroup F) :=
    Quotient.lift (normClass F m h) (fun x y hxy ↦ (normClass_eq_iff F m h x y).mpr hxy)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro x y hxy
    exact Quotient.sound ((normClass_eq_iff F m h x y).mp hxy)
  · intro y
    refine Quotient.inductionOn y ?_
    intro y
    obtain ⟨a, ha⟩ := hm (y : G)
    let x := a⁻¹ * F a
    have hy : F (y : G) = y := y.property
    have hx : (F ^ m) x = x := by
      dsimp only [x]
      rw [map_mul, map_inv, ← commute_pow_apply, ha, map_mul, hy]
      group
    let xx : fixedGroup (F ^ m) := ⟨x, hx⟩
    have hax : F a = a * (xx : G) := by
      dsimp only [xx, x]
      group
    have hf : f (Quotient.mk (twistedSetoid F m) xx) = normClass F m h xx := rfl
    refine ⟨Quotient.mk (twistedSetoid F m) xx, hf.trans ?_⟩
    have he : normRepresentative F m xx a hax = y := by
      apply Subtype.ext
      change (F ^ m) a * a⁻¹ = (y : G)
      rw [ha]
      group
    change normClass F m h xx = ConjClasses.mk y
    rw [← he]
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    exact (related_iff_isConj_norm F m (h xx).choose_spec hax).mp ⟨1, by simp⟩

end

end TruthMines.Core.NumberTheory.Automorphic.Shintani
