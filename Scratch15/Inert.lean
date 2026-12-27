module
public import Scratch15.Signs

/-! Testing Selmer classes only on the two conjugation types.
An element g of either type acts by an involution on the torsion
module. The local test uses the quotient by the image of g-1. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open TruthMines.Core.NumberTheory.EllipticArithmetic
open ContinuousCohomology Selmer groupCohomology
open scoped Classical
namespace Projection.Inert
open Projection.Signs
variable {G : Type} [Group G] {A : Rep ℤ G}

def test (A : Rep ℤ G) (c g : G) : Prop :=
  A.ρ g = A.ρ c ∨ A.ρ g = -A.ρ c

def matchAt (x y : cocycles₁ A) (g : G) : Prop :=
  ∃ v : A, x g - y g = A.ρ g v - v

theorem projected {x y : cocycles₁ A} {g : G} (hg : A.ρ g * A.ρ g = 1)
    (e : matchAt x y g) : A.ρ g ((x-y) g) + (x-y) g = 0 := by
  obtain ⟨v,hv⟩ := e
  rw [show (x-y) g = x g - y g from rfl,hv,map_sub]
  rw [show A.ρ g (A.ρ g v) = v from DFunLike.congr_fun hg v]
  abel

theorem coset {z : cocycles₁ A} {t h : G}
    (hh : A.ρ h = 1)
    (ht : A.ρ t (z t) + z t = 0)
    (hht : A.ρ (h*t) (z (h*t)) + z (h*t) = 0) :
    A.ρ t (z h) + z h = 0 := by
  rw [rule z,map_mul,hh,one_mul] at hht
  change A.ρ t (z t + z h) + (z t + z h) = 0 at hht
  rw [map_add,add_add_add_comm,ht,zero_add] at hht
  exact hht

theorem faithful {n : ℕ} (hn : Odd n) (kill : ∀ x : A, n • x = 0)
    {s c : G} (hs : A.ρ s = -1) (hc : A.ρ c * A.ρ c = 1)
    (x y : cocycles₁ A) (h : ∀ g, test A c g → matchAt x y g) :
    H1π A x = H1π A y := by
  have h1 : ∀ g, test A c g → A.ρ g ((x-y) g) + (x-y) g = 0 := by
    intro g e
    apply projected _ (h g e)
    rcases e with e|e <;> simp [e,hc]
  have ht : ∀ g, A.ρ g = 1 → (x-y) g = 0 := by
    intro g hg
    have hp := coset hg (h1 c (.inl rfl)) (h1 (g*c) (.inl (by rw [map_mul,hg,one_mul])))
    have he : A.ρ (s*c) = -A.ρ c := by rw [map_mul,hs,neg_one_mul]
    have hm := coset hg (h1 (s*c) (.inr he))
      (h1 (g*(s*c)) (.inr (by rw [map_mul,hg,one_mul,he])))
    rw [he] at hm
    change -(A.ρ c ((x-y) g)) + (x-y) g = 0 at hm
    have h2 : (x-y) g + (x-y) g = 0 := by
      rw [← zero_add ((x-y) g + _),← add_neg_cancel (A.ρ c ((x-y) g)),
        add_add_add_comm,hp,hm,zero_add,add_neg_cancel]
    obtain ⟨k,rfl⟩ := hn
    have hz := kill ((x-y) g)
    rw [add_smul,one_smul,mul_smul,smul_comm, two_nsmul,h2,smul_zero,zero_add] at hz
    exact hz
  simpa [sub_eq_zero] using scalar hn kill hs (x-y) ht

variable (F : IntermediateField ℚ ℂ) [NumberField F] (W : WeierstrassCurve F)
  [W.IsElliptic] {n : ℕ}

theorem finite_inert (hn : Odd n) {s c} (hs : (WTorsion W n).ρ s = -1)
    (hc : (WTorsion W n).ρ c * (WTorsion W n).ρ c = 1)
    (r : pointSelmerN F W n → cocycles₁ (WTorsion W n))
    (hr : ∀ a, H1π _ (r a) = (compare F W n a.val).val) :
    ∃ V : Finset _, (∀ g ∈ V, test (WTorsion W n) c g) ∧
    ∀ a b, (∀ g ∈ V, matchAt (r a) (r b) g) → a = b := by
  let I := ↥(pointSelmerN F W n)
  let : Finite I := finite_pointSelmerN F W (by obtain ⟨k,rfl⟩ := hn; omega)
  let := Fintype.ofFinite I
  have h : ∀ z : I × I, ∃ g, test (WTorsion W n) c g ∧
      (matchAt (r z.1) (r z.2) g → z.1 = z.2) := by
    intro z
    by_cases hz : z.1 = z.2
    · exact ⟨c,.inl rfl,fun _ => hz⟩
    by_contra! ht
    apply hz
    have e := faithful hn (killed (WModule W) n) hs hc (r z.1) (r z.2)
      fun g hg => (ht g hg).1
    rw [hr,hr] at e
    exact Subtype.ext ((compare F W n).injective (Subtype.ext e))
  choose g hg he using h
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · intro y hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    exact hg z
  · intro a b hab
    exact he (a,b) (hab _ (Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,rfl⟩))

end Projection.Inert
