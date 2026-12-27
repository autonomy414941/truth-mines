import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalEulerMass
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! One step in counting finite subschemes of a smooth arithmetic surface. -/

set_option autoImplicit false
noncomputable section
namespace Projection.Flags

variable {R : Type*} [CommRing R] (p : R) (J : Ideal R)

def dep (I : Ideal R) := I.colon ({p} : Set R)
theorem mem_dep {x : R} : x ∈ dep p J ↔ p * x ∈ J := by
  rw [dep, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]

def layer (f : R) : Ideal R := Ideal.span {f} ⊔ Ideal.span {p} * J

theorem mem_layer {f x : R} : x ∈ layer p J f ↔
    ∃ a b : R, b ∈ J ∧ x = f*a+p*b := by
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hu
    obtain ⟨b,hb,rfl⟩ := Ideal.mem_span_singleton_mul.mp hv
    exact ⟨a, b, hb, rfl⟩
  · rintro ⟨a,b,hb,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton.mpr ⟨a,rfl⟩,_,
      Ideal.mem_span_singleton_mul.mpr ⟨b,hb,rfl⟩,rfl⟩

def fibre (f : R) := {I : Ideal R //
  dep p I = J ∧ I ⊔ Ideal.span {p} = Ideal.span {f} ⊔ Ideal.span {p}}

theorem layer_dep (hp : ∀ x : R, p*x = 0 → x = 0) (f : R) (hf : f ∈ J)
    (hr : ∀ a, p ∣ f*a → p ∣ a) : dep p (layer p J f) = J := by
  ext x
  rw [mem_dep, mem_layer]
  constructor
  · rintro ⟨a,b,hb,he⟩
    obtain ⟨c,rfl⟩ := hr a ⟨x-b, by rw [mul_sub,he]; ring⟩
    have hh : x = c*f + b := sub_eq_zero.mp (hp _ (by rw [mul_sub, he]; ring))
    rw [hh]
    exact J.add_mem (J.mul_mem_left c hf) hb
  · intro h
    exact ⟨0,x,h,by simp⟩

theorem layer_mod (f x : R) : layer p J (f+p*x) ⊔ Ideal.span {p} =
    Ideal.span {f} ⊔ Ideal.span {p} := by
  have hle : Ideal.span {p} * J ≤ Ideal.span {p} := Ideal.mul_le_left
  rw [layer, sup_assoc, sup_eq_right.mpr hle]
  apply le_antisymm
  · refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) le_sup_right
    exact Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton_self _,_,
      Ideal.mem_span_singleton.mpr ⟨x,rfl⟩,rfl⟩
  · refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) le_sup_right
    exact Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton_self _,_,
      Ideal.mem_span_singleton.mpr ⟨-x,rfl⟩,by ring⟩

theorem recover {I : Ideal R} {g : R} (hi : dep p I = J) (hg : g ∈ I)
    (he : I ⊔ Ideal.span {p} = Ideal.span {g} ⊔ Ideal.span {p}) :
    I = layer p J g := by
  ext x
  rw [mem_layer]
  constructor
  · intro h
    obtain ⟨t,ht,s,hs,heq⟩ := Submodule.mem_sup.mp
      (he ▸ (show x ∈ I ⊔ Ideal.span {p} from Submodule.mem_sup_left h) :
        x ∈ Ideal.span {g} ⊔ Ideal.span {p})
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp ht
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hs
    refine ⟨a,b,?_,heq.symm⟩
    rw [← hi, mem_dep, show p*b = x - g*a by rw [← heq]; ring]
    exact I.sub_mem h (I.mul_mem_right _ hg)
  · rintro ⟨a,b,hb,rfl⟩
    rw [← hi, mem_dep] at hb
    exact I.add_mem (I.mul_mem_right a hg) hb


variable {p J} {f : R}

theorem layer_eq {x y : R} (hx : dep p (layer p J (f+p*x)) = J)
    (hy : dep p (layer p J (f+p*y)) = J) :
    layer p J (f+p*x) = layer p J (f+p*y) ↔ x-y ∈ J := by
  have base (z : R) : f+p*z ∈ layer p J (f+p*z) :=
    Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)
  constructor
  · intro h
    have hx' := base x
    rw [h] at hx'
    rw [← hy, mem_dep, show p*(x-y) = f+p*x-(f+p*y) by ring]
    exact Ideal.sub_mem _ hx' (base y)
  · intro h
    have hh : p*(x-y) ∈ layer p J (f+p*x) := (mem_dep p _).mp (by rw [hx]; exact h)
    apply recover p J hx
    · rw [show f+p*y = f+p*x - p*(x-y) by ring]
      exact Ideal.sub_mem _ (base x) hh
    · rw [layer_mod, ← layer_mod p J f y]
      rw [layer, sup_assoc, sup_eq_right.mpr (Ideal.mul_le_left (I := Ideal.span {p}) (J := J))]

variable (hp : ∀ x : R, p*x = 0 → x = 0)
    (hf : f ∈ J) (hr : ∀ a, p ∣ f*a → p ∣ a)

include hp hf hr in
theorem lifted_dep {x : R} (hx : p*x ∈ J) : dep p (layer p J (f+p*x)) = J := by
  apply layer_dep p J hp _ (J.add_mem hf hx)
  intro a ha
  apply hr
  rw [add_mul,mul_assoc] at ha
  exact (dvd_add_left (dvd_mul_right p (x*a))).mp ha

include hp hf hr in
def layerEquiv : {x : R ⧸ J // Ideal.Quotient.mk J p * x = 0} ≃ fibre p J f := by
  let A := {x : R ⧸ J // Ideal.Quotient.mk J p * x = 0}
  choose g hg using (fun x : A ↦ Ideal.Quotient.mk_surjective x.val)
  have hd (x : A) : dep p (layer p J (f+p*g x)) = J := by
    apply lifted_dep hp hf hr
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_mul,hg,x.property]
  let F : A → fibre p J f := fun x ↦ ⟨layer p J (f+p*g x),hd x,layer_mod p J _ _⟩
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro x y he
    have h : g x - g y ∈ J := (layer_eq (hd x) (hd y)).mp (congrArg Subtype.val he)
    apply Subtype.ext
    rw [← hg x,← hg y,← sub_eq_zero,← map_sub,Ideal.Quotient.eq_zero_iff_mem]
    exact h
  · rintro ⟨I,hi,he⟩
    have h : f ∈ I ⊔ Ideal.span {p} := by
      rw [he]
      exact Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)
    obtain ⟨u,hu,v,hv,huv⟩ := Submodule.mem_sup.mp h
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hv
    let y := -c
    have hl : f+p*y ∈ I := by rw [show f+p*y = u by dsimp [y]; rw [← huv]; ring]; exact hu
    have hpy : p*y ∈ J := by
      have ht : f+p*y ∈ J := by
        rw [← hi,mem_dep]
        exact I.mul_mem_left _ hl
      exact (J.add_mem_iff_right hf).mp ht
    let x : A := ⟨Ideal.Quotient.mk J y, by
      rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem]; exact hpy⟩
    refine ⟨x, Subtype.ext ?_⟩
    change layer p J (f+p*g x) = I
    calc
      _ = layer p J (f+p*y) := (layer_eq (hd x) (lifted_dep hp hf hr hpy)).mpr <| by
        rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,hg]
        exact sub_self _
      _ = I := (recover p J hi hl (by
        rw [he]
        have hm := layer_mod p J f y
        rw [layer,sup_assoc,sup_eq_right.mpr (Ideal.mul_le_left (I := Ideal.span {p}) (J := J))] at hm
        exact hm.symm)).symm

end Projection.Flags
