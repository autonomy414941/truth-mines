module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtaleKummerExact

/-!
# The genuine Kummer connecting classes and their finite reductions

The integral Kummer short exact sequence provides the actual connecting
homomorphism in every degree. Its maps to all finite Kummer sequences
give the finite reduction comparison by naturality of the native
connecting morphisms. The rational class is obtained from the actual
localization map of the Tate coefficient sheaf.
-/

@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{u}) (l : ℕ)

/-- The genuine finite Kummer complex at order `l^n`. -/
def finiteProEtaleKummerComplex (n : ℕ) : ShortComplex (proAb X) :=
  ShortComplex.mk (muProEtaleInclusion X (l^n)) (gmProEtalePower X (l^n))
    (kernel.condition _)

/-- The maps from the integral to the actual finite Kummer complex. -/
def integralToFiniteProEtaleKummer (n : ℕ) :
    integralProEtaleKummerComplex X l ⟶ finiteProEtaleKummerComplex X l n where
  τ₁ := limit.π (finiteMuDiagram X l) (op n)
  τ₂ := limit.π (gmPowerDiagram X l) (op n)
  τ₃ := 𝟙 _
  comm₁₂ := (integralTateToGmRoot_π X l (op n)).symm
  comm₂₃ := by
    change limit.π (gmPowerDiagram X l) (op n) ≫ gmProEtalePower X (l^n) =
      gmRootProjection X l ≫ 𝟙 _
    rw [Category.comp_id]
    exact gmRootLimit_π_power X l (op n)

/-- The true map between the Kummer complexes on two finite stages. -/
def finiteProEtaleKummerTransition (m n : ℕ) (h : m ≤ n) :
    finiteProEtaleKummerComplex X l n ⟶ finiteProEtaleKummerComplex X l m where
  τ₁ := muProEtaleTransition X (l^n) (l^m) (l^(n-m)) (tatePrimePowerSplit l m n h)
  τ₂ := gmProEtalePower X (l^(n-m))
  τ₃ := 𝟙 _
  comm₁₂ := muProEtaleTransition_inclusion X _ _ _ _
  comm₂₃ := by
    change gmProEtalePower X (l^(n-m)) ≫ gmProEtalePower X (l^m) =
      gmProEtalePower X (l^n) ≫ 𝟙 _
    rw [Category.comp_id, gmProEtalePower_comp, ← pow_add, Nat.add_sub_of_le h]

variable (hl : 0 < l) (hu : IsUnit (l : Γ(X, ⊤)))

include hl hu in
/-- The actual finite power map is epic, as the integral projection
factors through it. -/
theorem gmProEtalePower_epi_pow (n : ℕ) : Epi (gmProEtalePower X (l^n)) := by
  let _ := gmRootProjection_epi X l hl hu
  exact epi_of_epi_fac (gmRootLimit_π_power X l (op n))

include hl hu in
/-- The finite Kummer sequence on the genuine small pro-étale site. -/
theorem finiteProEtaleKummer_shortExact (n : ℕ) :
    (finiteProEtaleKummerComplex X l n).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  mono_f := inferInstanceAs (Mono (muProEtaleInclusion X (l^n)))
  epi_g := gmProEtalePower_epi_pow X l hl hu n

/-- Connecting morphism for the genuine integral Tate coefficient
sheaf, in every degree. -/
def integralProEtaleKummerConnecting (q : ℕ) :
    (gmProEtaleSheaf X).H q →+ (integralTateSheaf X l).H (q+1) :=
  Sheaf.H.δ (integralProEtaleKummer_shortExact X l hl hu) q (q+1) rfl

/-- Connecting morphism for the genuine finite root sheaf. -/
def finiteProEtaleKummerConnecting (n q : ℕ) :
    (gmProEtaleSheaf X).H q →+ (muProEtaleSheaf X (l^n)).H (q+1) :=
  Sheaf.H.δ (finiteProEtaleKummer_shortExact X l hl hu n) q (q+1) rfl

/-- The full genuine integral Kummer long exact sequence. -/
theorem integralProEtaleKummerLong_exact (q : ℕ) :
    (Sheaf.H.longSequence (integralProEtaleKummer_shortExact X l hl hu) q (q+1) rfl).Exact :=
  Sheaf.H.longSequence_exact _ _ _ _

/-- Reduction of the genuine integral connecting class is the actual
finite Kummer connecting class, for every degree and every stage. -/
theorem integralKummerConnecting_reduce (n q : ℕ) (x : (gmProEtaleSheaf X).H q) :
    Sheaf.H.map (limit.π (finiteMuDiagram X l) (op n)) (q+1)
        (integralProEtaleKummerConnecting X l hl hu q x) =
      finiteProEtaleKummerConnecting X l hl hu n q x := by
  have e := Sheaf.H.δ_naturality q (q+1) rfl
    (integralProEtaleKummer_shortExact X l hl hu)
    (finiteProEtaleKummer_shortExact X l hl hu n)
    (integralToFiniteProEtaleKummer X l n) x
  change finiteProEtaleKummerConnecting X l hl hu n q
      (Sheaf.H.map (𝟙 (gmProEtaleSheaf X)) q x) = _ at e
  rw [Sheaf.H.map_id_apply] at e
  exact e.symm

/-- All finite Kummer connecting classes respect the genuine power
transitions in the root tower. -/
theorem finiteKummerConnecting_reduce (m n : ℕ) (h : m ≤ n) (q : ℕ)
    (x : (gmProEtaleSheaf X).H q) :
    Sheaf.H.map (muProEtaleTransition X (l^n) (l^m) (l^(n-m)) (tatePrimePowerSplit l m n h))
        (q+1) (finiteProEtaleKummerConnecting X l hl hu n q x) =
      finiteProEtaleKummerConnecting X l hl hu m q x := by
  have e := Sheaf.H.δ_naturality q (q+1) rfl
    (finiteProEtaleKummer_shortExact X l hl hu n)
    (finiteProEtaleKummer_shortExact X l hl hu m)
    (finiteProEtaleKummerTransition X l m n h) x
  change finiteProEtaleKummerConnecting X l hl hu m q
      (Sheaf.H.map (𝟙 (gmProEtaleSheaf X)) q x) = _ at e
  rw [Sheaf.H.map_id_apply] at e
  exact e.symm

/-- The actual map from the integral Tate sheaf into its rationalization. -/
abbrev integralToRationalTateSheaf :
    integralTateSheaf X l ⟶ rationalTateSheaf X l :=
  colimit.ι (sheafPrimeLocalization X l (integralTateSheaf X l)) 0

/-- The connecting class in the genuine rational Tate cohomology,
obtained by localizing the actual integral class. -/
def rationalProEtaleKummerConnecting (q : ℕ) :
    (gmProEtaleSheaf X).H q →+ (rationalTateSheaf X l).H (q+1) :=
  (Sheaf.H.map (integralToRationalTateSheaf X l) (q+1)).comp
    (integralProEtaleKummerConnecting X l hl hu q)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
