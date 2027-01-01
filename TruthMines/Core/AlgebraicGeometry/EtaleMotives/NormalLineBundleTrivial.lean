module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalRationalUnits
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleChowClass
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RingedSitePicardTensor

/-! # A rational frame with zero adjusted divisor trivializes a line module
The actual scalar correction becomes a unit on every frame open of
a normal integral scheme. Local corrected frames agree on overlaps
by equality of their coordinates in the function field. The native
sheaf of frames glues them, giving a genuine global section. -/
@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {M : X.Modules}

theorem sectionRationalUnit_injective (U : X.Opens) (hU : Nonempty U) :
    Function.Injective (sectionRationalUnit (X := X) U hU) := by
  letI : Nonempty U := hU
  intro a b hab
  apply Units.ext
  apply X.germToFunctionField_injective U
  exact congrArg Units.val hab

/-- Actual scaled generator of a frame. -/
def scaledFrame (e : RationalFrame M) (v : Γ(X,e.U)ˣ) :
    FrameSection X.sheaf M (op e.U) :=
  frameAct X.sheaf M (op e.U) (Additive.ofMul v) (frameSectionOfIso X.sheaf M e.U e.frame)

theorem scaledFrame_restrict_value (e : RationalFrame M) (v : Γ(X,e.U)ˣ)
    {W : X.Opens} (hW : W ≤ e.U) :
    ((frameSectionPresheaf X.sheaf M).map (homOfLE hW).op (scaledFrame e v)).val =
      openFrameEquiv e.frame hW (X.presheaf.map (homOfLE hW).op v.val) := by
  change M.val.restrictₛₗ (homOfLE hW).op
    (v.val • openFrameEquiv e.frame (le_refl _) 1) = _
  rw [LinearMap.map_smulₛₗ]
  change (X.presheaf.map (homOfLE hW).op v.val) •
      M.presheaf.map (homOfLE hW).op (openFrameEquiv e.frame (le_refl _) 1) = _
  rw [openFrameEquiv_restrict, map_one, ← (openFrameEquiv e.frame hW).map_smul, smul_eq_mul, mul_one]

/-- Scaling by coefficients of one fixed rational frame produces a
matching family of actual frames. -/
theorem scaledFrames_compatible (e e' f : RationalFrame M) (q : X.functionFieldˣ)
    (v : Γ(X,e.U)ˣ) (v' : Γ(X,e'.U)ˣ)
    (hv : sectionRationalUnit e.U e.nonempty v = rationalFrameRatio e f * q⁻¹)
    (hv' : sectionRationalUnit e'.U e'.nonempty v' = rationalFrameRatio e' f * q⁻¹) :
    (frameSectionPresheaf X.sheaf M).map (homOfLE inf_le_left : e.U ⊓ e'.U ⟶ e.U).op
      (scaledFrame e v) =
    (frameSectionPresheaf X.sheaf M).map (homOfLE inf_le_right : e.U ⊓ e'.U ⟶ e'.U).op
      (scaledFrame e' v') := by
  let W := e.U ⊓ e'.U
  letI : Nonempty W := ⟨⟨genericPoint X,nonemptyPointGenericOpen e.U e.nonempty,
    nonemptyPointGenericOpen e'.U e'.nonempty⟩⟩
  let r := openFrameTransition e.frame e'.frame (show W ≤ e.U from inf_le_left)
    (show W ≤ e'.U from inf_le_right)
  let a := Units.map (X.presheaf.map (homOfLE (show W ≤ e.U from inf_le_left)).op).hom.toMonoidHom v
  let b := Units.map (X.presheaf.map (homOfLE (show W ≤ e'.U from inf_le_right)).op).hom.toMonoidHom v'
  have H : a = r*b := by
    apply sectionRationalUnit_injective W inferInstance
    rw [map_mul]
    change sectionRationalUnit W inferInstance a = sectionRationalUnit W inferInstance r *
      sectionRationalUnit W inferInstance b
    rw [show sectionRationalUnit W inferInstance a = sectionRationalUnit e.U e.nonempty v from
         sectionRationalUnit_res inf_le_left e.nonempty inferInstance v,
        show sectionRationalUnit W inferInstance b = sectionRationalUnit e'.U e'.nonempty v' from
         sectionRationalUnit_res inf_le_right e'.nonempty inferInstance v',
        ← rationalFrameRatio_on e e' W inferInstance inf_le_left inf_le_right, hv,hv',
        ← mul_assoc,rationalFrameRatio_mul]
  apply Subtype.ext
  rw [scaledFrame_restrict_value,scaledFrame_restrict_value]
  change openFrameEquiv e.frame (show W ≤ e.U from inf_le_left) a.val =
    openFrameEquiv e'.frame (show W ≤ e'.U from inf_le_right) b.val
  rw [H, Units.val_mul, mul_comm, ← smul_eq_mul,
    (openFrameEquiv e.frame (show W ≤ e.U from inf_le_left)).map_smul]
  have htrans : openFrameEquiv e.frame (show W ≤ e.U from inf_le_left) r.val =
      openFrameEquiv e'.frame (show W ≤ e'.U from inf_le_right) 1 :=
    basisTransitionUnit_spec _ _
  rw [htrans, ← (openFrameEquiv e'.frame inf_le_right).map_smul, smul_eq_mul,mul_one]

variable [NoetherianSpace X]

/-- If the divisor of a rational frame equals a principal Weil
divisor, the actual line module has a global frame. -/
theorem exists_topFrame_of_principal_divisor (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hM : IsRankOneSchemeModule M) (f : RationalFrame M) (q : X.functionFieldˣ)
    (hdiv : cartierWeilCycle X (frameSectionCartier hM f) = principalCycle q.val) :
    Nonempty (FrameSection X.sheaf M (op (⊤ : X.Opens))) := by
  classical
  let e (x : X) := pointFrame hM x
  have hx (x : X) : x ∈ (e x).U := mem_pointFrame hM x
  have H (x : X) : ∃ v : Γ(X,(e x).U)ˣ,
      sectionRationalUnit (e x).U (e x).nonempty v = rationalFrameRatio (e x) f * q⁻¹ := by
    letI : Nonempty (e x).U := (e x).nonempty
    apply normalUnit_of_ord_zero hn
    intro y hy _
    have hh := congrArg (fun c : AlgebraicCycle X ℤ => c y) hdiv
    change cartierOrder X (frameSectionCartier hM f) y = X.ord q.val y at hh
    rw [cartierOrder, frameSectionCartier_eval hM (e x) f hy, cartierGermOrder_principal] at hh
    change X.ord ((rationalFrameRatio (e x) f * q⁻¹).val) y = 0
    rw [Units.val_mul, X.ord_mul (rationalFrameRatio (e x) f).ne_zero (q⁻¹).ne_zero, hh]
    have h1 := X.ord_mul (x := y) (f := 1) (g := 1) one_ne_zero one_ne_zero
    rw [mul_one] at h1
    have hzero : X.ord (q*q⁻¹ : X.functionFieldˣ).val y = 0 := by
      rw [mul_inv_cancel]
      change X.ord 1 y = 0
      omega
    rw [Units.val_mul, X.ord_mul q.ne_zero (q⁻¹).ne_zero] at hzero
    exact hzero
  choose v hv using H
  let U (x : X) := (e x).U
  let p (x : X) := scaledFrame (e x) (v x)
  let i (x : X) : U x ⟶ ⊤ := homOfLE le_top
  have hcover : (⊤ : X.Opens) ≤ iSup U := fun x _ => Opens.mem_iSup.mpr ⟨x,hx x⟩
  let F : TopCat.Sheaf (Type u) X := frameSheaf X.sheaf M
  have hcompat : TopCat.Presheaf.IsCompatible F.obj U p := by
    intro x y
    exact scaledFrames_compatible (e x) (e y) f q (v x) (v y) (hv x) (hv y)
  obtain ⟨z,_,_⟩ := F.existsUnique_gluing' U ⊤ i hcover p hcompat
  exact ⟨z⟩

/-- A global section of the genuine frame sheaf trivializes its
native first cohomology class. -/
theorem lineBundleClass_zero_of_topFrame (hM : IsRankOneSchemeModule M)
    (p : FrameSection X.sheaf M (op (⊤ : X.Opens))) :
    lineBundleClass X.sheaf M ((locallyInhabited_frame_iff_scheme M).2 hM) = 0 := by
  let T := frameTorsor X.sheaf M ((locallyInhabited_frame_iff_scheme M).2 hM)
  apply (AdditiveSheafTorsor.classH_eq_zero_iff_section T).2
  refine ⟨{ app := fun U => ↾fun _ =>
              (frameSectionPresheaf X.sheaf M).map (homOfLE (le_top : U.unop ≤ ⊤)).op p
            naturality := ?_ }⟩
  intro U V f
  apply ConcreteCategory.hom_ext
  intro x
  change (frameSectionPresheaf X.sheaf M).map (homOfLE (le_top : V.unop ≤ ⊤)).op p =
    (frameSectionPresheaf X.sheaf M).map f ((frameSectionPresheaf X.sheaf M).map
      (homOfLE (le_top : U.unop ≤ ⊤)).op p)
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
