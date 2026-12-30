module

public import TruthMines.Results.JacobianDoubleGap.Pivot
public import TruthMines.Results.JacobianDoubleGap.Extra

/-!
# Products on a truncated interval with one allowed exceptional layer
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s u v d D L a b k w o : ℤ}
variable {P Q F G Z H S R A B E : LaurentPolyY K} {I J : Polynomial K}
variable {t z i j l n e f : ℤ} {T Y U V : LaurentPolyY K} {x y : RatY K}

theorem cap_product (hf : Bound r s w F) (hg : Bound r s a G)
    (cf : Cap r s w j F) (cg : Cap r s a l G) : Cap r s (w+a) (j+l) (F*G) := by
  intro p hp hw
  obtain ⟨x,hx,y,hy,rfl,_⟩ := exists_add_of_mem_support_mul hp
  rw [weight_add] at hw
  have := hf _ hx
  have := hg _ hy
  rw [Prod.snd_add,Nat.cast_add]
  exact add_le_add (cf _ hx (by omega)) (cg _ hy (by omega))

theorem band_sub (hf : Band r s u v w o k j F)
    (hg : Band r s u v w o k j G) : Band r s u v w o k j (F-G) := by
  refine ⟨hf.bound.sub hg.bound,?_⟩
  intro p hp hw
  by_cases hh : p ∈ F.coeff.support
  · exact hf.cut _ hh hw
  rw [Finsupp.notMem_support_iff] at hh
  rw [Finsupp.mem_support_iff,coeff_sub,hh,zero_sub,neg_ne_zero] at hp
  exact hg.cut _ (Finsupp.mem_support_iff.mpr hp) hw

theorem full_band (hf : Bound r s w F) (hg : Bound u v o F) :
    Band r s u v w o k j F := ⟨hf,fun p hp _ => .inl (hg p hp)⟩

/-- The top is capped at j. At the last weight an excess of at most e
additional transverse exponents is admitted. -/
structure Layer (r s u v k e w o j : ℤ) (F : LaurentPolyY K) : Prop where
  band : Band r s u v w o k (j+e) F
  cap : Cap r s w j F

theorem layer_of_band (hr : 0<r) (hs : u*s<r*v) (hk : 0<k)
    (he : r*o-u*w=(r*v-u*s)*j) (hb : Band r s u v w o k (j+e) F) :
    Layer r s u v k e w o j F := by
  refine ⟨hb,?_⟩
  intro p hp hw
  have ho : weight u v p ≤ o := (hb.cut p hp (by omega)).resolve_right (by omega)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hs)
  rw [← weights,hw,← he]
  have := mul_le_mul_of_nonneg_left ho hr.le
  omega

theorem Pivot.layer (h : Pivot r s u v w o j F) (hr : 0<r) (hs : u*s<r*v) :
    Layer r s u v k e w o j F := ⟨full_band h.lim h.prev,h.cap hr hs⟩

theorem Layer.add (h : Layer r s u v k e w o j F)
    (g : Layer r s u v k e w o j G) : Layer r s u v k e w o j (F+G) :=
  ⟨h.band.add g.band,cap_sum h.cap g.cap⟩

theorem Layer.neg (h : Layer r s u v k e w o j F) : Layer r s u v k e w o j (-F) := by
  have hh : ∀ p ∈ (-F).coeff.support, p ∈ F.coeff.support := by
    intro p hp
    rwa [Finsupp.mem_support_iff,coeff_neg,neg_ne_zero,← Finsupp.mem_support_iff] at hp
  exact ⟨⟨limit_neg h.band.bound,fun p hp => h.band.cut p (hh p hp)⟩,
    fun p hp => h.cap p (hh p hp)⟩

theorem Layer.mul (h : Layer r s u v k e w o j F) (g : Layer r s u v k e a b l G) :
    Layer r s u v k e (w+a) (o+b) (j+l) (F*G) := by
  refine ⟨⟨h.band.bound.mul g.band.bound,?_⟩,cap_product h.band.bound g.band.bound h.cap g.cap⟩
  intro p hp hw
  obtain ⟨x,hx,y,hy,rfl,_⟩ := exists_add_of_mem_support_mul hp
  rw [weight_add] at hw
  have bx := h.band.bound _ hx
  have by' := g.band.bound _ hy
  rw [weight_add,weight_add,Prod.snd_add,Nat.cast_add]
  rcases h.band.cut _ hx (by omega) with h₁|⟨h₁,c₁⟩
  · rcases g.band.cut _ hy (by omega) with h₂|⟨h₂,c₂⟩
    · exact .inl (add_le_add h₁ h₂)
    have := h.cap _ hx (by omega)
    right;constructor <;> omega
  have := g.cap _ hy (by omega)
  right;constructor <;> omega

theorem Layer.recast (h : Layer r s u v k e w o j F)
    (hw : w=a) (ho : o=b) (hj : j=l) : Layer r s u v k e a b l F :=
  hw ▸ ho ▸ hj ▸ h

end
end TruthMines.JacobianDoubleGap
