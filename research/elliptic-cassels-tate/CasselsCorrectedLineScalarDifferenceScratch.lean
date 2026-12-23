import CasselsActualCompletionLineClassScratch
import CasselsScalarObstructionLiftScratch

set_option autoImplicit false
noncomputable section

namespace CasselsCorrectedLineScalarDifferenceScratch

open CategoryTheory Rep groupCohomology WeierstrassCurve Affine
open CasselsScalarObstructionLiftScratch CasselsGeometricLocalResidualScratch
open CasselsWeierstrassRestrictedTwistScratch CasselsTwistedLineCochainScratch
open CasselsGeometricLineScalarCocycleScratch CasselsNativeScalarLiftScratch

section Generic

variable {G : Type} [Group G] {A B : Rep.{0,0,0} ℤ G} (i : A ⟶ B)
variable (f f' : cocycles₂ B) (c : G × G → A)

private theorem differential_scalar_difference
    (hi : Function.Injective i.hom)
    (hf : ∀ p, i.hom (c p) = f' p - f p) :
    c ∈ cocycles₂ A := by
  apply (native_cocycle_iff_d2 _ _).2
  intro g h k
  apply hi
  let φ := i.hom.toLinearMap.toAddMonoidHom
  have hmap : ∀ g x, φ ((action A) g x) = (action B) g (φ x) :=
    fun g x => hom_comm_apply i g x
  have h0 : d₂ (action B) (fun a b => f (a,b)) g h k = 0 :=
    (native_cocycle_iff_d2 B (fun p => f p)).1 f.prop g h k
  have h1 : d₂ (action B) (fun a b => f' (a,b)) g h k = 0 :=
    (native_cocycle_iff_d2 B (fun p => f' p)).1 f'.prop g h k
  have he : (fun a b => φ (c (a,b))) = fun a b => f' (a,b) - f (a,b) :=
    funext fun a => funext fun b => hf (a,b)
  change φ (d₂ (action A) (fun a b => c (a,b)) g h k) = φ 0
  rw [← d₂_map (action A) (action B) φ hmap,he,d₂_sub]
  exact (congrArg₂ (· - ·) h1 h0).trans (by simp)

end Generic

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable {Γ : Type} [Group Γ] (σ : Γ →* Gal(F/K))
variable (a b : PointCocycle (F := F) W σ)
local notation "L" => Affine.FunctionField (W.baseChange F)
local notation "A" => scalarUnitRep σ
local notation "B" => twistUnitRep W σ a

private theorem scalarRatio {U V : Type} [CommGroup U] [CommGroup V]
    (j : U →* V) (l : V) (s t : U) :
    Additive.ofMul (j (s / t)) =
      Additive.ofMul (l / j t) - Additive.ofMul (l / j s) := by
  rw [map_div]
  simp only [div_eq_mul_inv,ofMul_mul,ofMul_inv]
  abel

/-- Two genuine scalar corrections of the same geometric line
cochain differ by an actual global field-unit 2-cocycle. -/
theorem corrected_line_difference
    (f f' : cocycles₂ B) (t t' : Γ → Γ → Fˣ)
    (ht : ∀ g h, f (g,h) = Additive.ofMul (lineCochain W σ a b g h /
      Units.map (algebraMap F L).toMonoidHom (t g h)))
    (ht' : ∀ g h, f' (g,h) = Additive.ofMul (lineCochain W σ a b g h /
      Units.map (algebraMap F L).toMonoidHom (t' g h))) :
    ∃ c : cocycles₂ A, ∀ g h,
      (scalarCoefficient W σ a).hom (c (g,h)) = f' (g,h) - f (g,h) := by
  let i := scalarCoefficient W σ a
  let c (p : Γ × Γ) : A := Additive.ofMul (t p.1 p.2 / t' p.1 p.2)
  have hc (p : Γ × Γ) : i.hom (c p) = f' p - f p := by
    rcases p with ⟨g,h⟩
    let l := lineCochain W σ a b g h
    let j := Units.map (algebraMap F L).toMonoidHom
    exact (scalarRatio j l (t g h) (t' g h)).trans (congrArg₂ (· - ·) (ht' g h).symm (ht g h).symm)
  exact ⟨⟨c,differential_scalar_difference i f f' c (scalarCoefficient_injective W σ a) hc⟩,
    fun g h => hc (g,h)⟩

#print axioms corrected_line_difference

end CasselsCorrectedLineScalarDifferenceScratch
