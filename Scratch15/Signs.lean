module
public import Scratch15.ShaOrbit

/-! A simultaneous sign test on torsion-trivial elements.
The scalar -1 acts on the coefficient module. It is not required
to be central in the absolute Galois group. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open TruthMines.Core.NumberTheory.EllipticArithmetic
open ContinuousCohomology Selmer groupCohomology
open scoped Classical

namespace Projection.Signs
variable {G : Type} [Group G] {A : Rep ℤ G}

theorem rule (z : cocycles₁ A) (a b : G) : z (a*b) = A.ρ a (z b) + z a :=
  (mem_cocycles₁_iff _).mp z.prop a b

theorem descend (z : cocycles₁ A)
    (h : ∀ g, A.ρ g = 1 → z g = 0) {a b : G} (e : A.ρ a = A.ρ b) :
    z a = z b := by
  have hc := rule z
  have ht : A.ρ (a*b⁻¹) = 1 := by rw [map_mul,e,←map_mul,mul_inv_cancel,map_one]
  have hz := hc (a*b⁻¹) b
  rw [inv_mul_cancel_right,ht,h _ ht,add_zero] at hz
  exact hz

theorem scalar {n : ℕ} (hn : Odd n) (kill : ∀ x : A, n • x = 0)
    {s : G} (hs : A.ρ s = -1) (z : cocycles₁ A)
    (h : ∀ g, A.ρ g = 1 → z g = 0) : H1π A z = 0 := by
  obtain ⟨m,rfl⟩ := hn
  have hc := rule z
  rw [H1π_eq_zero_iff]
  refine ⟨m • z s, ?_⟩
  funext g
  have hsg : A.ρ (s*g) = A.ρ (g*s) := by simp [hs]
  have he := descend z h hsg
  rw [hc,hc,hs] at he
  change -z g + z s = A.ρ g (z s) + z g at he
  have h2 : A.ρ g (z s) - z s = -(z g + z g) := by
    rw [eq_sub_iff_add_eq.mpr he.symm]
    abel
  change A.ρ g (m • z s) - m • z s = z g
  rw [map_nsmul,←smul_sub,h2,smul_neg,←two_nsmul,←mul_smul,Nat.mul_comm]
  have hz := kill (z g)
  rw [add_smul,one_smul] at hz
  exact neg_eq_iff_add_eq_zero.mpr hz

/-- Two proper subgroups cannot cover the kernel of the action. -/
theorem one_sign (x y : cocycles₁ A)
    (h : ∀ g, A.ρ g = 1 → x g = 0 ∨ y g = 0) :
    (∀ g, A.ρ g = 1 → x g = 0) ∨ (∀ g, A.ρ g = 1 → y g = 0) := by
  by_contra! hn
  obtain ⟨⟨g,hg,hx⟩,⟨k,hk,hy⟩⟩ := hn
  have t := h (g*k) (by rw [map_mul,hg,hk,one_mul])
  rw [rule x,
    rule y, hg,
    (h g hg).resolve_left hx,(h k hk).resolve_right hy] at t
  simp [hx,hy] at t

theorem sign_class {n : ℕ} (hn : Odd n) (kill : ∀ x : A, n • x = 0)
    {s : G} (hs : A.ρ s = -1) (x y : cocycles₁ A)
    (h : ∀ g, A.ρ g = 1 → x g = y g ∨ x g = -y g) :
    H1π A x = H1π A y ∨ H1π A x = - H1π A y := by
  have ht : ∀ g, A.ρ g = 1 → (x-y) g = 0 ∨ (x+y) g = 0 := by
    intro g hg
    change x g - y g = 0 ∨ x g + y g = 0
    rw [sub_eq_zero,add_eq_zero_iff_eq_neg]
    exact h g hg
  rcases one_sign _ _ ht with h1|h1
  · left
    simpa [sub_eq_zero] using scalar hn kill hs _ h1
  · right
    simpa [add_eq_zero_iff_eq_neg] using scalar hn kill hs _ h1

theorem killed (A : Rep ℤ G) (n : ℕ) (x : repTorsion A n) : n • x = 0 := by
  apply Subtype.ext
  exact x.prop

variable (F : IntermediateField ℚ ℂ) [NumberField F]
  (W : WeierstrassCurve F) {n : ℕ}

abbrev compare (n : ℕ) := discreteH1Comparison (WTorsion W n)
    (repTorsion_locallyConstant (WModule W) n (locallyConstant_pointOrbit W))

theorem selmer_sign (hn : Odd n) {s} (hs : (WTorsion W n).ρ s = -1)
    (a b : pointSelmerN F W n) (x y : cocycles₁ (WTorsion W n))
    (hx : H1π _ x = (compare F W n a.val).val)
    (hy : H1π _ y = (compare F W n b.val).val)
    (h : ∀ g, (WTorsion W n).ρ g = 1 → x g = y g ∨ x g = -y g) :
    a = b ∨ a = -b := by
  have ht := sign_class hn (killed (WModule W) n) hs x y h
  rw [hx,hy] at ht
  rcases ht with h0|h0
  · exact Or.inl (Subtype.ext ((compare F W n).injective (Subtype.ext h0)))
  · right
    apply Subtype.ext
    apply (compare F W n).injective
    rw [show (-b).val = -b.val from rfl, map_neg]
    exact Subtype.ext h0


/-- A single finite set suffices simultaneously for all pairs of
Selmer classes. The passage to rational primes uses Chebotarev. -/
theorem finite_test [W.IsElliptic] (hn : Odd n) {s} (hs : (WTorsion W n).ρ s = -1)
    (r : pointSelmerN F W n → cocycles₁ (WTorsion W n))
    (hr : ∀ a, H1π _ (r a) = (compare F W n a.val).val) :
    ∃ V : Finset _, (∀ g ∈ V, (WTorsion W n).ρ g = 1) ∧
    ∀ a b, (∀ g ∈ V, r a g = r b g ∨ r a g = -r b g) → a = b ∨ a = -b := by
  let I := ↥(pointSelmerN F W n)
  let : Finite I := finite_pointSelmerN F W (by obtain ⟨k,rfl⟩ := hn; omega)
  let := Fintype.ofFinite I
  have h : ∀ x : I × I, ∃ g, (WTorsion W n).ρ g = 1 ∧
      ((r x.1 g = r x.2 g ∨ r x.1 g = -r x.2 g) → x.1 = x.2 ∨ x.1 = -x.2) := by
    intro x
    by_cases hx : x.1 = x.2 ∨ x.1 = -x.2
    · exact ⟨1, map_one _, fun _ => hx⟩
    by_contra! ht
    apply hx
    exact selmer_sign F W hn hs _ _ _ _ (hr _) (hr _) fun g hg => (ht g hg).1
  choose g hg husing using h
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact hg x
  · intro a b hab
    exact husing (a,b) (hab _ (Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,rfl⟩))

end Projection.Signs
