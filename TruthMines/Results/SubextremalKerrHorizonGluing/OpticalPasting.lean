module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarExtension
public import TruthMines.Results.SubextremalKerrHorizonGluing.AngularShapeJunction

/-!
# Smoothly joining two exact overlapping vacuum optical seeds
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Pulse Optics Rotation AreaJunction TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}

def upperClamp (a δ v : ℝ) := a+(v-a)*leftCut a δ v
def lowerClamp (a δ v : ℝ) := -upperClamp (-a) δ (-v)

lemma upperClamp_smooth (a δ : ℝ) : ContDiff ℝ ∞ (upperClamp a δ) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul (leftCut_smooth a δ))

lemma lowerClamp_smooth (a δ : ℝ) : ContDiff ℝ ∞ (lowerClamp a δ) :=
  (upperClamp_smooth (-a) δ).neg.comp contDiff_id.neg

lemma upperClamp_eq {a δ v : ℝ} (hδ : 0<δ) (h : v≤a+δ) : upperClamp a δ v=v := by
  rw [upperClamp,leftCut_one hδ h,mul_one]; ring

lemma lowerClamp_eq {a δ v : ℝ} (hδ : 0<δ) (h : a-δ≤v) : lowerClamp a δ v=v := by
  rw [lowerClamp,upperClamp_eq hδ (by linarith)]; ring

lemma upperClamp_range {a δ l u v : ℝ} (hδ : 0<δ) (hl : l<a) (hu : a+2*δ<u) (hv : l<v) :
    upperClamp a δ v∈Ioo l u := by
  by_cases h : v≤a+δ
  · rw [upperClamp_eq hδ h]
    exact ⟨hv,by linarith⟩
  · by_cases h' : a+2*δ≤v
    · rw [upperClamp,leftCut_zero hδ h',mul_zero,add_zero]
      exact ⟨hl,by linarith⟩
    · have h₀ := leftCut_nonneg a δ v
      have h₁ := leftCut_le_one a δ v
      unfold upperClamp
      have hV : 0≤v-a := by linarith
      have hB := mul_le_mul_of_nonneg_left h₁ hV
      exact ⟨by linarith [mul_nonneg hV h₀],by linarith⟩

lemma lowerClamp_range {a δ l u v : ℝ} (hδ : 0<δ) (hl : l<a-2*δ) (hu : a<u) (hv : v<u) :
    lowerClamp a δ v∈Ioo l u := by
  obtain ⟨h₁,h₂⟩ := upperClamp_range (a:=-a) (δ:=δ) (l:=-u) (u:=-l) (v:=-v)
    hδ (by linarith) (by linarith) (by linarith)
  exact ⟨by unfold lowerClamp; linarith,by unfold lowerClamp; linarith⟩

def pastedField (a δ : ℝ) (F G : Field X) : Field X :=
  blendAngular (leftCut a δ)
    (fun x z=>F x (generatorChange (upperClamp (a+2*δ) δ) z))
    (fun x z=>G x (generatorChange (lowerClamp a δ) z))

lemma pastedField_left {a δ : ℝ} (hδ : 0<δ) {F G : Field X} {x : X} {z : Vec4}
    (hz : z 1≤a+δ) : pastedField a δ F G x z=F x z := by
  unfold pastedField blendAngular
  rw [leftCut_one hδ hz]
  have he : generatorChange (upperClamp (a+2*δ) δ) z=z := by
    ext i; fin_cases i <;> simp [generatorChange,upperClamp_eq hδ (by linarith : z 1≤a+2*δ+δ)]
  simp only [he]
  ring

lemma pastedField_right {a δ : ℝ} (hδ : 0<δ) {F G : Field X} {x : X} {z : Vec4}
    (hz : a+2*δ≤z 1) : pastedField a δ F G x z=G x z := by
  unfold pastedField blendAngular
  rw [leftCut_zero hδ hz]
  have he : generatorChange (lowerClamp a δ) z=z := by
    ext i; fin_cases i <;> simp [generatorChange,lowerClamp_eq hδ (by linarith : a-δ≤z 1)]
  simp only [he]
  ring

lemma pastedField_middle {a δ : ℝ} (hδ : 0<δ) {F G : Field X} {x : X} {z : Vec4}
    (hz : a-δ≤z 1 ∧ z 1≤a+3*δ) (he : F x z=G x z) :
    pastedField a δ F G x z=F x z := by
  have e₀ : generatorChange (upperClamp (a+2*δ) δ) z=z := by
    ext i; fin_cases i <;> simp [generatorChange,upperClamp_eq hδ (by linarith [hz.2] : z 1≤a+2*δ+δ)]
  have e₁ : generatorChange (lowerClamp a δ) z=z := by
    ext i; fin_cases i <;> simp [generatorChange,lowerClamp_eq hδ hz.1]
  unfold pastedField blendAngular
  simp only [e₀,e₁,← he]
  ring

variable {P Q T : Patch} {a δ : ℝ} {F G : Field X}

lemma paste_upper_map (hδ : 0<δ) (hlo : P.lo=T.lo) (hl : P.lo<a+2*δ) (hh : a+4*δ<P.hi) :
    MapsTo (upperClamp (a+2*δ) δ) (Ioo T.lo T.hi) (Ioo P.lo P.hi) :=
  fun _ hv=>upperClamp_range hδ hl (by linarith) (hlo.symm ▸ hv.1)

lemma paste_lower_map (hδ : 0<δ) (hhi : Q.hi=T.hi) (hl : Q.lo<a-2*δ) (hh : a<Q.hi) :
    MapsTo (lowerClamp a δ) (Ioo T.lo T.hi) (Ioo Q.lo Q.hi) :=
  fun _ hv=>lowerClamp_range hδ hl hh (hhi.symm ▸ hv.2)

lemma pastedField_rep (hδ : 0<δ) (hp : P.chart=T.chart) (hq : Q.chart=T.chart)
    (hlo : P.lo=T.lo) (hhi : Q.hi=T.hi)
    (hl : P.lo<a+2*δ) (hh : a+4*δ<P.hi) (hl' : Q.lo<a-2*δ) (hh' : a<Q.hi)
    (hF : Rep P s F) (hG : Rep Q s G) :
    Rep T s (pastedField a δ F G) :=
  blendAngular_rep (leftCut_smooth a δ)
    (hF.timeCompose hp (upperClamp_smooth (a+2*δ) δ) (paste_upper_map hδ hlo hl hh))
    (hG.timeCompose hq (lowerClamp_smooth a δ) (paste_lower_map hδ hhi hl' hh'))

lemma pastedField_fixed (hF : Fixed F) (hG : Fixed G) : Fixed (pastedField a δ F G) := by
  apply blendAngular_fixed
  · intro x z
    change F x (generatorChange _ (projH4 z))=F x (generatorChange _ z)
    rw [generatorChange_proj,hF]
  · intro x z
    change G x (generatorChange _ (projH4 z))=G x (generatorChange _ z)
    rw [generatorChange_proj,hG]

end TruthMines.SubextremalKerrHorizonGluing.Collar
