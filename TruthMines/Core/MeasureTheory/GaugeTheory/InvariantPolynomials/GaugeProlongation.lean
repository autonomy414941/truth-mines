module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.JetCoordinateAction
public import Mathlib.Algebra.Module.Equiv.Basic

/-! # Full second gauge-prolongation jet group and Utiyama descent

The zeroth gauge group acts through its given adjoint representation.
Together with the group of invertible coordinate second jets it acts
by automorphisms on the identity-valued gauge two-jet kernel. The full
group is their semidirect product, with its actual connection-jet action
and projection to the residual coordinate/constant-gauge group.

The final theorem is the set-level Proposition 52.3 of
Kolár--Michor--Slovák, *Natural Operations in Differential Geometry*,
and the standard-fiber construction in §52.4.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

variable {I L G : Type*} [Fintype I] [LieRing L] [LieAlgebra ℝ L] [Group G]

/-- Algebraic data for the specified bracket-preserving group
representation. The intended geometric instance is the gauge
group's actual adjoint action; the structure does not identify L
with the Lie algebra of an arbitrary abstract group. Only elements
of the specified group act, not unrelated Lie automorphisms. -/
structure GaugeAdjoint (G L : Type*) [Group G] [LieRing L] [LieAlgebra ℝ L] where
  representation : G →* (L ≃ₗ[ℝ] L)
  map_bracket : ∀ g x y, representation g ⁅x,y⁆ = ⁅representation g x,representation g y⁆

namespace GaugeAdjoint

variable (Ad : GaugeAdjoint G L)

/-- The adjoint transformation as a Lie algebra isomorphism. -/
def lieEquiv (g : G) : L ≃ₗ⁅ℝ⁆ L where
  toLieHom := { (Ad.representation g).toLinearMap with
    map_lie' := fun {x y} => Ad.map_bracket g x y }
  invFun := (Ad.representation g).symm
  left_inv := (Ad.representation g).left_inv
  right_inv := (Ad.representation g).right_inv

@[simp] theorem lieEquiv_one (x : L) : Ad.lieEquiv 1 x = x := by
  change Ad.representation 1 x = x
  rw [map_one]
  rfl

@[simp] theorem lieEquiv_mul (g h : G) (x : L) :
    Ad.lieEquiv (g*h) x = Ad.lieEquiv g (Ad.lieEquiv h x) := by
  change Ad.representation (g*h) x = Ad.representation g (Ad.representation h x)
  rw [map_mul]
  rfl

end GaugeAdjoint

/-- Constant gauge action on the logarithmic coefficients. -/
def colorGauge (e : L ≃ₗ⁅ℝ⁆ L) (u : IdentityGaugeSecondJet I L) :
    IdentityGaugeSecondJet I L where
  first i := e (u.first i)
  second i j := e (u.second i j)
  symmetric i j := by rw [u.symmetric]

omit [Fintype I] in
theorem colorFirstJet_gaugeFirstJetAct (e : L ≃ₗ⁅ℝ⁆ L)
    (u : IdentityGaugeSecondJet I L) (J : ConnectionFirstJet I L) :
    colorFirstJet e (gaugeFirstJetAct u J) =
      gaugeFirstJetAct (colorGauge e u) (colorFirstJet e J) := by
  apply ConnectionFirstJet.ext
  · funext i
    simp [colorFirstJet,gaugeFirstJetAct,colorGauge]
  · funext i j
    simp [colorFirstJet,gaugeFirstJetAct,colorGauge,e.map_lie]

/-- Constant gauge transformations act by automorphisms on the
BCH two-jet kernel. -/
def colorGaugeAut (e : L ≃ₗ⁅ℝ⁆ L) : MulAut (IdentityGaugeSecondJet I L) where
  toFun := colorGauge e
  invFun := colorGauge e.symm
  left_inv u := by
    apply IdentityGaugeSecondJet.ext
    · funext i; simp [colorGauge]
    · funext i j; simp [colorGauge]
  right_inv u := by
    apply IdentityGaugeSecondJet.ext
    · funext i; simp [colorGauge]
    · funext i j; simp [colorGauge]
  map_mul' v u := by
    apply IdentityGaugeSecondJet.ext
    · funext i; simp [colorGauge]
    · funext i j; simp [colorGauge,e.map_lie]

/-- The constant gauge action on the kernel descends from the given
adjoint homomorphism. -/
def colorGaugeAction (Ad : GaugeAdjoint G L) : G →* MulAut (IdentityGaugeSecondJet I L) where
  toFun g := colorGaugeAut (Ad.lieEquiv g)
  map_one' := by
    apply MulEquiv.ext
    intro u
    apply IdentityGaugeSecondJet.ext
    · funext i; exact Ad.lieEquiv_one _
    · funext i j; exact Ad.lieEquiv_one _
  map_mul' g h := by
    apply MulEquiv.ext
    intro u
    apply IdentityGaugeSecondJet.ext
    · funext i; exact Ad.lieEquiv_mul _ _ _
    · funext i j; exact Ad.lieEquiv_mul _ _ _

theorem coordinateJetPullback_colorFirstJet (q : CoordinateSecondJet (I → ℝ))
    (e : L ≃ₗ⁅ℝ⁆ L) (J : ConnectionFirstJet I L) :
    coordinateJetPullback q (colorFirstJet e J) =
      colorFirstJet e (coordinateJetPullback q J) := by
  rw [coordinateJetPullback_eq,coordinateJetPullback_eq q J]
  apply ConnectionFirstJet.ext
  · funext i
    simp [colorFirstJet,coordinatePullbackFirstJet,map_sum,map_smul]
  · funext i j
    simp [colorFirstJet,coordinatePullbackFirstJet,map_sum,map_smul]

theorem coordinateGaugePullback_colorGauge (q : CoordinateSecondJet (I → ℝ))
    (e : L ≃ₗ⁅ℝ⁆ L) (u : IdentityGaugeSecondJet I L) :
    coordinateGaugePullback q (colorGauge e u) =
      colorGauge e (coordinateGaugePullback q u) := by
  have he := coordinateJetPullback_colorFirstJet q e (⟨u.first,u.second⟩ : ConnectionFirstJet I L)
  apply IdentityGaugeSecondJet.ext
  · exact congrArg ConnectionFirstJet.A he
  · exact congrArg ConnectionFirstJet.D he

/-- The residual group in the KMS projection: the invertible second
coordinate jet and the actual zeroth gauge transformation. -/
abbrev GaugeResidualGroup (I G : Type*) [Group G] [Fintype I] :=
  CoordinateSecondJet (I → ℝ) × G

/-- The commuting coordinate and constant-gauge automorphisms combine
to the action of the residual group on the gauge-jet kernel. -/
def gaugeResidualAut (Ad : GaugeAdjoint G L) :
    GaugeResidualGroup I G →* MulAut (IdentityGaugeSecondJet I L) where
  toFun r := coordinateGaugeAction r.1 * colorGaugeAction Ad r.2
  map_one' := by simp
  map_mul' r s := by
    have hc : Commute (colorGaugeAction (I:=I) Ad r.2) (coordinateGaugeAction (L:=L) s.1) := by
      apply MulEquiv.ext
      intro u
      exact (coordinateGaugePullback_colorGauge s.1 (Ad.lieEquiv r.2) u).symm
    change coordinateGaugeAction (r.1*s.1) * colorGaugeAction Ad (r.2*s.2) =
      (coordinateGaugeAction r.1 * colorGaugeAction Ad r.2) *
        (coordinateGaugeAction s.1 * colorGaugeAction Ad s.2)
    rw [map_mul,map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (colorGaugeAction Ad r.2),hc.eq,mul_assoc]

/-- The full prolongation group, written by its kernel and residual
factors. It is the standard KMS semidirect decomposition, in the
left-pullback convention for coordinate jets. -/
abbrev GaugeProlongation2 (Ad : GaugeAdjoint G L) :=
  IdentityGaugeSecondJet I L ⋊[gaugeResidualAut (I:=I) Ad] GaugeResidualGroup I G

/-- Actual projection to the residual group. -/
def gaugeProlongationProjection (Ad : GaugeAdjoint G L) :
    GaugeProlongation2 (I:=I) Ad →* GaugeResidualGroup I G :=
  SemidirectProduct.rightHom

/-- Residual action on first connection jets. -/
def residualConnectionAct (Ad : GaugeAdjoint G L) (r : GaugeResidualGroup I G)
    (J : ConnectionFirstJet I L) : ConnectionFirstJet I L :=
  coordinateJetPullback r.1 (colorFirstJet (Ad.lieEquiv r.2) J)

theorem residualConnectionAct_one (Ad : GaugeAdjoint G L) (J : ConnectionFirstJet I L) :
    residualConnectionAct Ad 1 J = J := by
  change coordinateJetPullback 1 (colorFirstJet (Ad.lieEquiv 1) J) = J
  rw [coordinateJetPullback_one]
  apply ConnectionFirstJet.ext
  · funext i; exact Ad.lieEquiv_one _
  · funext i j; exact Ad.lieEquiv_one _

theorem residualConnectionAct_mul (Ad : GaugeAdjoint G L) (r s : GaugeResidualGroup I G)
    (J : ConnectionFirstJet I L) :
    residualConnectionAct Ad (r*s) J = residualConnectionAct Ad r (residualConnectionAct Ad s J) := by
  have h : colorFirstJet (Ad.lieEquiv (r.2*s.2)) J =
      colorFirstJet (Ad.lieEquiv r.2) (colorFirstJet (Ad.lieEquiv s.2) J) := by
    apply ConnectionFirstJet.ext
    · funext i; exact Ad.lieEquiv_mul _ _ _
    · funext i j; exact Ad.lieEquiv_mul _ _ _
  change coordinateJetPullback (r.1*s.1) (colorFirstJet (Ad.lieEquiv (r.2*s.2)) J) =
    coordinateJetPullback r.1 (colorFirstJet (Ad.lieEquiv r.2)
      (coordinateJetPullback s.1 (colorFirstJet (Ad.lieEquiv s.2) J)))
  rw [h,coordinateJetPullback_mul,coordinateJetPullback_colorFirstJet]

theorem residualConnectionAct_gaugeFirstJetAct (Ad : GaugeAdjoint G L) (r : GaugeResidualGroup I G)
    (u : IdentityGaugeSecondJet I L) (J : ConnectionFirstJet I L) :
    residualConnectionAct Ad r (gaugeFirstJetAct u J) =
      gaugeFirstJetAct (gaugeResidualAut Ad r u) (residualConnectionAct Ad r J) := by
  change coordinateJetPullback r.1 (colorFirstJet (Ad.lieEquiv r.2) (gaugeFirstJetAct u J)) =
    gaugeFirstJetAct (coordinateGaugePullback r.1 (colorGauge (Ad.lieEquiv r.2) u))
      (coordinateJetPullback r.1 (colorFirstJet (Ad.lieEquiv r.2) J))
  rw [colorFirstJet_gaugeFirstJetAct,coordinateJetPullback_gaugeFirstJetAct]

/-- The action of the full gauge-prolongation group on first
connection jets, with inhomogeneous gauge transformation following
the residual transformation. -/
def gaugeProlongationAct (Ad : GaugeAdjoint G L) (w : GaugeProlongation2 (I:=I) Ad)
    (J : ConnectionFirstJet I L) : ConnectionFirstJet I L :=
  gaugeFirstJetAct w.left (residualConnectionAct Ad w.right J)

theorem gaugeProlongationAct_one (Ad : GaugeAdjoint G L) (J : ConnectionFirstJet I L) :
    gaugeProlongationAct Ad 1 J = J := by
  change gaugeFirstJetAct 1 (residualConnectionAct Ad 1 J) = J
  rw [residualConnectionAct_one,IdentityGaugeSecondJet.gaugeFirstJetAct_one]

theorem gaugeProlongationAct_mul (Ad : GaugeAdjoint G L)
    (w v : GaugeProlongation2 (I:=I) Ad) (J : ConnectionFirstJet I L) :
    gaugeProlongationAct Ad (w*v) J = gaugeProlongationAct Ad w (gaugeProlongationAct Ad v J) := by
  change gaugeFirstJetAct (gaugeSecondJetCompose w.left (gaugeResidualAut Ad w.right v.left))
      (residualConnectionAct Ad (w.right*v.right) J) =
    gaugeFirstJetAct w.left (residualConnectionAct Ad w.right
      (gaugeFirstJetAct v.left (residualConnectionAct Ad v.right J)))
  rw [residualConnectionAct_mul,gaugeFirstJetAct_compose,residualConnectionAct_gaugeFirstJetAct]

/-- The group action on the actual connection fiber. -/
@[instance_reducible] def gaugeProlongationMulAction (Ad : GaugeAdjoint G L) :
    MulAction (GaugeProlongation2 (I:=I) Ad) (ConnectionFirstJet I L) where
  smul := gaugeProlongationAct Ad
  one_smul := gaugeProlongationAct_one Ad
  mul_smul := gaugeProlongationAct_mul Ad

/-- The induced residual action on curvature arrays. -/
def residualCurvatureAct (Ad : GaugeAdjoint G L) (r : GaugeResidualGroup I G)
    (F : AlternatingCurvature I L) : AlternatingCurvature I L :=
  formalCoordinateCurvature (fun a i => r.1.linear (Pi.basisFun ℝ I i) a)
    (colorCurvature (Ad.lieEquiv r.2) F)

theorem formalJetCurvature_residualConnectionAct (Ad : GaugeAdjoint G L)
    (r : GaugeResidualGroup I G) (J : ConnectionFirstJet I L) :
    formalJetCurvature (residualConnectionAct Ad r J) =
      residualCurvatureAct Ad r (formalJetCurvature J) := by
  unfold residualConnectionAct residualCurvatureAct
  rw [coordinateJetPullback_eq]
  have hs (a i j : I) :
      r.1.hessian (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j) a =
        r.1.hessian (Pi.basisFun ℝ I j) (Pi.basisFun ℝ I i) a := by rw [r.1.symmetric]
  let Q : Matrix I I ℝ := fun a i => r.1.linear (Pi.basisFun ℝ I i) a
  let H : I → I → I → ℝ := fun a i j => r.1.hessian (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j) a
  exact (formalJetCurvature_coordinatePullback Q H hs (colorFirstJet (Ad.lieEquiv r.2) J)).trans
    (congrArg (formalCoordinateCurvature Q) (formalJetCurvature_color (Ad.lieEquiv r.2) J))

theorem residualCurvatureAct_one (Ad : GaugeAdjoint G L) (F : AlternatingCurvature I L) :
    residualCurvatureAct Ad 1 F = F := by
  have h := formalJetCurvature_residualConnectionAct Ad 1 (curvatureNormalJet F)
  rw [residualConnectionAct_one,formalJetCurvature_normalJet] at h
  exact h.symm

theorem residualCurvatureAct_mul (Ad : GaugeAdjoint G L) (r s : GaugeResidualGroup I G)
    (F : AlternatingCurvature I L) :
    residualCurvatureAct Ad (r*s) F = residualCurvatureAct Ad r (residualCurvatureAct Ad s F) := by
  have h := formalJetCurvature_residualConnectionAct Ad (r*s) (curvatureNormalJet F)
  rw [residualConnectionAct_mul,formalJetCurvature_residualConnectionAct,
    formalJetCurvature_residualConnectionAct,formalJetCurvature_normalJet] at h
  exact h.symm

/-- The residual group acts on the actual curvature fiber. -/
@[instance_reducible] def residualCurvatureMulAction (Ad : GaugeAdjoint G L) :
    MulAction (GaugeResidualGroup I G) (AlternatingCurvature I L) where
  smul := residualCurvatureAct Ad
  one_smul := residualCurvatureAct_one Ad
  mul_smul := residualCurvatureAct_mul Ad

theorem formalJetCurvature_gaugeProlongationAct (Ad : GaugeAdjoint G L)
    (w : GaugeProlongation2 (I:=I) Ad) (J : ConnectionFirstJet I L) :
    formalJetCurvature (gaugeProlongationAct Ad w J) =
      residualCurvatureAct Ad (gaugeProlongationProjection Ad w) (formalJetCurvature J) := by
  change formalJetCurvature (gaugeFirstJetAct w.left (residualConnectionAct Ad w.right J)) = _
  have hh : formalJetCurvature (gaugeFirstJetAct w.left (residualConnectionAct Ad w.right J)) =
      formalJetCurvature (residualConnectionAct Ad w.right J) := by
    apply Subtype.ext
    funext i j
    exact firstJetCurvature_gaugeFirstJetAct _ _ _ _
  rw [hh,formalJetCurvature_residualConnectionAct]
  rfl

/-- KMS Proposition 52.3 in formal coordinates. An equivariant map to
a residual group space factors uniquely through the true curvature
fiber, equivariantly for the group of invertible coordinate two-jets
and the given gauge group's adjoint representation. -/
theorem firstJetInvariant_equivariant_curvatureFactorization {T : Type*}
    (Ad : GaugeAdjoint G L) [MulAction (GaugeResidualGroup I G) T]
    (f : ConnectionFirstJet I L → T)
    (hf : ∀ w J, f (gaugeProlongationAct Ad w J) =
      gaugeProlongationProjection Ad w • f J) :
    ∃! g : AlternatingCurvature I L → T,
      (∀ J, f J = g (formalJetCurvature J)) ∧
      ∀ r F, g (residualCurvatureAct Ad r F) = r • g F := by
  have hk (u : IdentityGaugeSecondJet I L) (J : ConnectionFirstJet I L) :
      f (gaugeFirstJetAct u J) = f J := by
    have h := hf (⟨u,1⟩ : GaugeProlongation2 (I:=I) Ad) J
    change f (gaugeFirstJetAct u (residualConnectionAct Ad 1 J)) = (1 : GaugeResidualGroup I G) • f J at h
    simpa only [residualConnectionAct_one,one_smul] using h
  obtain ⟨g,hg,hu⟩ := (firstJetInvariant_iff_unique_curvatureFactorization f).mp hk
  refine ⟨g,⟨hg,?_⟩,fun k hk' => hu k hk'.1⟩
  intro r F
  have he := hf (⟨1,r⟩ : GaugeProlongation2 (I:=I) Ad) (curvatureNormalJet F)
  change f (gaugeFirstJetAct 1 (residualConnectionAct Ad r (curvatureNormalJet F))) =
    r • f (curvatureNormalJet F) at he
  rw [IdentityGaugeSecondJet.gaugeFirstJetAct_one,hg,hg,
    formalJetCurvature_residualConnectionAct,formalJetCurvature_normalJet] at he
  exact he

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials
