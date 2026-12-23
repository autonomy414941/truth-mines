module

public import TruthMines.Core.MeasureTheory.GaugeTheory.FutureObservables

/-!
# Spatial translations of genuine infinite lattice observables

The time coordinate is `0` and the three spatial coordinates are its successors.
Space translations commute with site reflection, including the orientation change
of temporal links, and preserve the actual gauge-invariant future-window domain.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

variable {G : Type*}

/-- Embed the integer spatial lattice into spacetime at zero time. -/
def spatialOffset (a : Fin 3 → ℤ) : SiteZ4 := Fin.cons 0 a

@[simp] theorem spatialOffset_time (a : Fin 3 → ℤ) : spatialOffset a 0 = 0 := rfl

@[simp] theorem spatialOffset_space (a : Fin 3 → ℤ) (i : Fin 3) :
    spatialOffset a i.succ = a i := Fin.cons_succ _ _ _

@[simp] theorem spatialOffset_zero : spatialOffset 0 = 0 := by
  funext i; exact Fin.cases rfl (fun k => by simp) i

@[simp] theorem spatialOffset_add (a b : Fin 3 → ℤ) :
    spatialOffset (a+b) = spatialOffset a + spatialOffset b := by
  funext i; exact Fin.cases (by simp) (fun k => by simp) i

@[simp] theorem spatialOffset_neg (a : Fin 3 → ℤ) :
    spatialOffset (-a) = -spatialOffset a := by
  funext i; exact Fin.cases (by simp) (fun k => by simp) i

/-- Pullback along any spacetime lattice displacement, at fixed link orientation. -/
def latticeTranslate (d : SiteZ4) (ω : LinkField G) : LinkField G :=
  fun e => ω (e.1 + d, e.2)

@[simp] theorem latticeTranslate_zero (ω : LinkField G) : latticeTranslate 0 ω = ω := by
  funext e
  simp [latticeTranslate]

theorem latticeTranslate_add (a b : SiteZ4) (ω : LinkField G) :
    latticeTranslate a (latticeTranslate b ω) = latticeTranslate (a+b) ω := by
  funext e
  simp [latticeTranslate, add_assoc]

theorem continuous_latticeTranslate [TopologicalSpace G] (a : SiteZ4) :
    Continuous (latticeTranslate (G := G) a) :=
  continuous_pi fun e => continuous_apply (e.1+a, e.2)

theorem shiftSiteZ4_add_offset (x d : SiteZ4) (i : Fin 4) :
    shiftSiteZ4 x i + d = shiftSiteZ4 (x+d) i := by
  funext k
  by_cases h : k = i
  · subst k; simp [shiftSiteZ4, add_right_comm]
  · simp [shiftSiteZ4, Function.update_of_ne h]

theorem timeSite_add_offset (j : ℤ) (x d : SiteZ4) :
    timeSite j x + d = timeSite j (x+d) := by
  funext k
  by_cases h : k = 0
  · subst k; simp [timeSite, add_right_comm]
  · simp [timeSite, Function.update_of_ne h]

theorem reflectSite_add_spatial (x : SiteZ4) (a : Fin 3 → ℤ) :
    reflectSite (x + spatialOffset a) = reflectSite x + spatialOffset a := by
  funext k
  by_cases h : k = 0
  · subst k; simp [reflectSite]
  · simp [reflectSite, Function.update_of_ne h]

theorem time_space_translate_comm (j : ℤ) (d : SiteZ4) (ω : LinkField G) :
    translate j (latticeTranslate d ω) = latticeTranslate d (translate j ω) := by
  funext e
  simp [translate, latticeTranslate, timeSite_add_offset]

theorem spatialTranslate_reflection [Inv G] (a : Fin 3 → ℤ) (ω : LinkField G) :
    latticeTranslate (spatialOffset a) (reflection ω) =
      reflection (latticeTranslate (spatialOffset a) ω) := by
  funext e
  by_cases h : e.2 = 0 <;>
    simp [latticeTranslate, reflection, h, reflectSite_add_spatial, timeSite_add_offset]

theorem latticeTranslate_gauge [Group G] (d : SiteZ4) (g : SiteZ4 → G) (ω : LinkField G) :
    latticeTranslate d (gaugeTransformZ4 g ω) =
      gaugeTransformZ4 (fun x => g (x+d)) (latticeTranslate d ω) := by
  funext e
  simp [latticeTranslate, gaugeTransformZ4, shiftSiteZ4_add_offset]

theorem DependsOnWindow.spatial {a b : ℤ} {F : LinkField G → ℂ} (h : DependsOnWindow a b F)
    (d : Fin 3 → ℤ) :
    DependsOnWindow a b (fun ω => F (latticeTranslate (spatialOffset d) ω)) := by
  intro u v huv
  apply h
  intro e h₁ h₂
  exact huv (e.1 + spatialOffset d, e.2) (by simpa using h₁) (by simpa using h₂)

/-- The same time window after translation through any spatial displacement. -/
def spatialObservable [Group G] [TopologicalSpace G] (a : Fin 3 → ℤ)
    (F : futureObservables G) : futureObservables G := by
  refine ⟨F.val.comp ⟨_, continuous_latticeTranslate (spatialOffset a)⟩, ?_, ?_⟩
  · intro g ω
    change F.val (latticeTranslate (spatialOffset a) (gaugeTransformZ4 g ω)) = _
    rw [latticeTranslate_gauge, F.property.1]
    rfl
  · obtain ⟨b, h⟩ := F.property.2
    exact ⟨b, h.spatial a⟩

theorem spatialObservable_apply [Group G] [TopologicalSpace G] (a : Fin 3 → ℤ)
    (F : futureObservables G) (ω : LinkField G) :
    (spatialObservable a F).val ω = F.val (latticeTranslate (spatialOffset a) ω) := rfl

@[simp] theorem spatialObservable_zero [Group G] [TopologicalSpace G] (F : futureObservables G) :
    spatialObservable 0 F = F := by
  apply Subtype.ext; ext ω
  simp [spatialObservable_apply]

theorem spatialObservable_add [Group G] [TopologicalSpace G] (a b : Fin 3 → ℤ)
    (F : futureObservables G) : spatialObservable a (spatialObservable b F) =
      spatialObservable (a+b) F := by
  apply Subtype.ext; ext ω
  simp [spatialObservable_apply, latticeTranslate_add, add_comm]

theorem forward_spatialObservable [Group G] [TopologicalSpace G] (n : ℕ) (a : Fin 3 → ℤ)
    (F : futureObservables G) : forwardObservable n (spatialObservable a F) =
      spatialObservable a (forwardObservable n F) := by
  apply Subtype.ext; ext ω
  simp [forwardObservable_apply, spatialObservable_apply, time_space_translate_comm]

/-- Space, unlike positive time, acts invertibly on the future observable domain. -/
def spatialObservableEquiv [Group G] [TopologicalSpace G] (a : Fin 3 → ℤ) :
    futureObservables G ≃ₗ[ℂ] futureObservables G where
  toFun := spatialObservable a
  invFun := spatialObservable (-a)
  left_inv F := by
    apply Subtype.ext; ext ω
    change F.val (latticeTranslate (spatialOffset a) (latticeTranslate (spatialOffset (-a)) ω)) = _
    simp [latticeTranslate_add]
  right_inv F := by
    apply Subtype.ext; ext ω
    change F.val (latticeTranslate (spatialOffset (-a)) (latticeTranslate (spatialOffset a) ω)) = _
    simp [latticeTranslate_add]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end TruthMines.Core.MeasureTheory.GaugeTheory
