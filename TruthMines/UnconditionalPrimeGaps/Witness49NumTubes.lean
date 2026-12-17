import TruthMines.UnconditionalPrimeGaps.Witness49NumBg45

/-!
# Certified `K = 49` Erased-Tag Profile Tubes `tildeF49` & `tildeU49` on `[0, β49]`

Pre-certifies the 10 `S_R = 88` Chebyshev tubes on `[0, β49]` for
`erasedTagCoeff 49 α49 g49 φ49` (`F49`) and `erasedTagCoeff 49 β49 g49 φ49` (`U49`).
-/

set_option autoImplicit false

namespace TruthMines.UnconditionalPrimeGaps

open MeasureTheory Set Real
open scoped BigOperators

lemma inChebTube_congr_fn {S : ℕ} {γ : ℝ} {cs : List ℤ} {eps : ℕ} {f g : ℝ → ℝ}
    (h : InChebTube S γ cs eps f) (hfg : f = g) : InChebTube S γ cs eps g :=
  hfg ▸ h

def promote54To88 (cs : List ℤ) : List ℤ :=
  chebScaleZ (twoPowZ 34) cs

lemma evalChebScaled_promote54To88 (γ : ℝ) (cs : List ℤ) :
    evalChebScaled 88 γ (promote54To88 cs) = evalChebScaled 54 γ cs := by
  ext x
  unfold promote54To88 evalChebScaled
  rw [evalChebZ_chebScaleZ, twoPowZ_eq]
  have hpow : ((2 : ℝ)⁻¹ ^ 88) * ((2 : ℝ) ^ 34) = (2 : ℝ)⁻¹ ^ 54 := by
    have h88 : (88 : ℕ) = 54 + 34 := rfl
    rw [h88, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, mul_one]
  linarith

private lemma inChebTube_promote54To88 (γ : ℝ) (cs : List ℤ) :
    InChebTube 88 γ (promote54To88 cs) 0 (evalChebScaled 54 γ cs) :=
  inChebTube_congr_fn (InChebTube.of_poly 88 γ (promote54To88 cs))
    (evalChebScaled_promote54To88 γ cs)

def sCgphi88 (cg cphi : List ℤ) : List ℤ × ℕ :=
  let gp109S := sChebMul (cg.map ofIntS) (cphi.map ofIntS)
  let sh21 := fastPow2 21
  optBind (forceSList (gp109S.map (fun x => sEdivNat x sh21))) ([], 0) fun c88S =>
  optBind (forceIntBList (c88S.map toIntS)) ([], 0) fun c88Z =>
  optBind (forceNatB (sShiftDownErr 0 21 gp109S c88S)) ([], 0) fun e88 =>
  (c88Z, e88)

private lemma map_toIntS_ofIntS_id : ∀ (cs : List ℤ), (cs.map ofIntS).map toIntS = cs
  | [] => rfl
  | a :: as => congrArg₂ List.cons (toIntS_ofIntS a) (map_toIntS_ofIntS_id as)

private lemma inChebTube_sCgphi88 (cg : List ℤ) (cphis : Fin 4 → List ℤ) (a : Fin 4) :
    InChebTube 88 α49 (sCgphi88 cg (cphis a)).1 (sCgphi88 cg (cphis a)).2
      (fun u => evalChebScaled 54 α49 cg u * evalChebScaled 54 α49 (cphis a) u) := by
  dsimp only [sCgphi88]
  rw [forceSList_eq, optBind_some, forceIntBList_eq, optBind_some, forceNatB_eq, optBind_some]
  set gp109S := sChebMul (cg.map ofIntS) ((cphis a).map ofIntS)
  set c88S := (gp109S.map (fun x => sEdivNat x (fastPow2 21))).map normS
  have hgp : gp109S.map toIntS = chebMulZ cg (cphis a) := by
    dsimp [gp109S]
    rw [map_toIntS_sChebMul, map_toIntS_ofIntS_id, map_toIntS_ofIntS_id]
  have hexact : evalChebScaled (88 + 21) α49 (gp109S.map toIntS) =
      fun u => evalChebScaled 54 α49 cg u * evalChebScaled 54 α49 (cphis a) u := by
    rw [hgp]; ext u
    have h109 : (88 + 21 : ℕ) = 54 + 54 + 1 := rfl
    rw [h109, evalChebScaled_chebMulZ]
  have h109_tube : InChebTube (88 + 21) α49 (gp109S.map toIntS) 0
      (fun u => evalChebScaled 54 α49 cg u * evalChebScaled 54 α49 (cphis a) u) :=
    inChebTube_congr_fn (InChebTube.of_poly (88 + 21) α49 (gp109S.map toIntS)) hexact
  have hsh := h109_tube.shiftDown α49_pos 88 21 (c88S.map toIntS)
  rwa [← sShiftDownErr_eq] at hsh

def l1OfTube88_49 (cs : List ℤ) (eps : ℕ) : ℕ :=
  ceilDivNat (132 * (chebL1Nat cs + eps)) 125

lemma l1_bound_of_inChebTube88_49 {cs : List ℤ} {eps : ℕ} {f : ℝ → ℝ}
    (hf : InChebTube 88 α49 cs eps f) :
    (∫ u in (0 : ℝ)..α49, |f u|) ≤ (l1OfTube88_49 cs eps : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
  calc (∫ u in (0 : ℝ)..α49, |f u|)
      ≤ ∫ _ in (0 : ℝ)..α49, (((chebL1Nat cs + eps : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) :=
        intervalIntegral.integral_mono_on α49_pos.le
          (hf.1.abs.intervalIntegrable 0 α49) intervalIntegrable_const
          (fun u hu => hf.sup_le α49_pos hu)
    _ = α49 * (((chebL1Nat cs + eps : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    _ = (((132 * (chebL1Nat cs + eps) : ℕ) : ℝ) / (125 : ℝ)) * ((2 : ℝ)⁻¹ ^ 88) := by
        unfold α49; push_cast; ring
    _ ≤ (l1OfTube88_49 cs eps : ℝ) * ((2 : ℝ)⁻¹ ^ 88) :=
        mul_le_mul_of_nonneg_right (le_ceilDivNat (by norm_num : 0 < 125)) (by positivity)

def fastSumFin4 (ts : Fin 4 → List ℤ × ℕ) : List ℤ × ℕ :=
  fastTubeAddZ (ts 0) (fastTubeAddZ (ts 1) (fastTubeAddZ (ts 2) (ts 3)))

lemma inChebTube_fastSumFin4 {S : ℕ} {γ : ℝ} (ts : Fin 4 → List ℤ × ℕ) (fs : Fin 4 → ℝ → ℝ)
    (h : ∀ a : Fin 4, InChebTube S γ (ts a).1 (ts a).2 (fs a)) :
    InChebTube S γ (fastSumFin4 ts).1 (fastSumFin4 ts).2 (fun x => ∑ a : Fin 4, fs a x) := by
  have hsum := inChebTube_fastTubeAddZ (h 0)
    (inChebTube_fastTubeAddZ (h 1) (inChebTube_fastTubeAddZ (h 2) (h 3)))
  have hfn : (fun x => fs 0 x + (fs 1 x + (fs 2 x + fs 3 x))) =
      (fun x => ∑ a : Fin 4, fs a x) := by
    ext x; rw [Fin.sum_univ_four]; ring
  exact inChebTube_congr_fn hsum hfn

def forcePM (pm : PackedMat) : Option PackedMat :=
  match pm with
  | PackedMat.mk mat pcols eJ l1J => some (PackedMat.mk mat pcols eJ l1J)

@[simp] lemma forcePM_eq (pm : PackedMat) : forcePM pm = some pm := by
  cases pm; rfl

def mkVec4 {α : Type} (a0 a1 a2 a3 : α) : Fin 4 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | _ => a3

lemma mkVec4_apply {α : Type} (f : Fin 4 → α) (a : Fin 4) :
    mkVec4 (f 0) (f 1) (f 2) (f 3) a = f a := by
  fin_cases a <;> rfl

def computeTildeListFromPM (nRows : ℕ) (pB pA : ℤ) (q : ℕ)
    (pmG : PackedMat) (pmGP : Fin 4 → PackedMat)
    (revH0 : List ℤ × ℕ) (revH : Fin 4 → List ℤ × ℕ) : List (List ℤ × ℕ) :=
  let c0 := fastApplyPM nRows pmG revH0
  let csum := fastSumFin4 (fun a => fastApplyPM nRows (pmGP a) (revH a))
  let r0 := fastTubeAddZ c0 (fastTubeDivNat 49 csum)
  let t0 := sAffineTube pB pA q r0.1 r0.2
  let ts := ([0, 1, 2, 3] : List (Fin 4)).map fun a =>
    let ra := fastTubeDivNat 49 (fastApplyPM nRows pmG (revH a))
    sAffineTube pB pA q ra.1 ra.2
  t0 :: ts

def computeTildeFU_gen (cg : List ℤ) (cphis : Fin 4 → List ℤ)
    (cHF0 : List ℤ) (cHF : Fin 4 → List ℤ) (cHU0 : List ℤ) (cHU : Fin 4 → List ℤ)
    (nCols nRows padSh : ℕ) : List (List ℤ × ℕ) × List (List ℤ × ℕ) :=
  let cg88 := promote54To88 cg
  let mkGP := fun a =>
    let gp := sCgphi88 cg (cphis a)
    fastBuildPackedMat gp.1 gp.2 (l1OfTube88_49 gp.1 gp.2) nCols nRows padSh
  optBind (forcePM (fastBuildPackedMat cg88 0 (l1OfTube88_49 cg88 0) nCols nRows padSh)) ([], []) fun pmG =>
  optBind (forcePM (mkGP 0)) ([], []) fun gp0 =>
  optBind (forcePM (mkGP 1)) ([], []) fun gp1 =>
  optBind (forcePM (mkGP 2)) ([], []) fun gp2 =>
  optBind (forcePM (mkGP 3)) ([], []) fun gp3 =>
  let pmGP := mkVec4 gp0 gp1 gp2 gp3
  let revHF0 := sAffineTube 0 (-1) 1 (promote54To88 cHF0) 0
  let revHF := fun a => sAffineTube 0 (-1) 1 (promote54To88 (cHF a)) 0
  let revHU0 := sAffineTube (-7) (-66) 59 (promote54To88 cHU0) 0
  let revHU := fun a => sAffineTube (-7) (-66) 59 (promote54To88 (cHU a)) 0
  (computeTildeListFromPM nRows 7 (-59) 66 pmG pmGP revHF0 revHF,
   computeTildeListFromPM nRows (-7) (-59) 66 pmG pmGP revHU0 revHU)

def tildeF49_list : List (List ℤ × ℕ) := [
  ([-6531354222560847741432875194, 5084210500261224998443220615, 522677928393188877849628540, -153670198944182728437102745, -460285162292405297092225, -12300039489485578493216806, -7397031346778266301833486, 1372877665676654969362156, 538593214817229504743237, 112143074953087520303869, 554114588559416766286806, 45955615996186066934036, -250005834558690687011114, -38783270747929289769954, 11591277267162580680972, -19522869891410159650930, -3757831108671448154647, -19567642159268941316032, 15099061633094810682990, -9707332846004612302822, 36094805261399957324094, -7402741146109331342854, 34914224195523124849005, -24050433318503133103851, -4265985831634410486428, -12289861241689429726500, -39454166709282910082653, 98719055826156299536758, -72779136080278161601004, 23369965009340861270980, -2653423784104044319246, -97286681193956414207, -95365147665075785209, -90111231396375128009, -44573383088442241636, 148148480796015940426, -16163524002690065401, 213649941209176303321, -445617577142583533690, 315714506095505089974, -95126697781795406499, 7906150060170370337, 1349284919638827051, -85099221927268648, -23121032531338109, -1903648981666877, -87945729659610, -2427310164170, -36311697299, -217639604, 0, 0], 2490),
  ([-379281138251197203423619790, 308052928934306786836762162, -3586558654731185023414072, 32596836026511931410097653, -28470216264826365995266714, 9541083007962609470938319, 650830083641722567646308, -1642018716701186863839663, 204926492368653496308519, 5591214201929941498473, 2011071607320720000704, -406065159554746747413, 197074175346888469779, -1164869770883640783083, 46774964309143819050, -1409824954026924041392, 369138631167371280122, -1279648501426237434930, 1170498011860662390993, -826833689852181973262, 1968652785947009189272, -535714287932947089456, 1503957746544184897160, -711634519125750623078, -991737680494202783500, 618477833813891619008, -3247066355211846148541, 5697644341195132334209, -3845880012019174958581, 1168216877524753660745, -137975053820243962449, -462071630355558276, 438206508895661396, 58546897749858401, 3839068247905960, 117074542276632, 769764421597, -23021649601, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 218),
  ([-114518892270872459236791113, 90323054957878187756224897, 69676901441702910916694216, -34375727108855628703845148, -12596761446054151772734620, 1381095908595729824874543, 7181276312565644333446099, 26640758961451981135586, -1102561987388602269301555, 57815101217537116850087, -7182944179157566390268, 345715390004699011885, -5111409966271362308177, 4622043623038667787308, -3217867258785012881072, 7650886019119767543902, -2780373224133914208732, 9013677237152865208097, -4078924433709338450463, 7047396904244740034412, -6147445442749393111247, 1016709173802061874896, -3734742469702799852532, -6881369444507862022410, 10224765757879407504360, -14036733620795085661984, 25992351791711299052445, -20618563230242211239984, 6018943892801594671058, -165755497480950775453, -88203289183083459127, -14206653020794821679, -1283291489569985305, 10519256496374522, 9470595705948581, 720527294935616, 24718387712873, 342563399186, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 153),
  ([-187195487874193839200954690, 129078197335278774124531514, 61736833066623233750124837, 667172346566098755579397, -37354399285356917600991750, 5366927085896374956986271, 10515354981684044483761023, -700738519216286792724711, -1376944842362464984030950, 86125926290899816347888, -4662082459862065770154, 251956495195059500635, -5001287008380129611519, 3936486296458478097882, -3213042583610534139818, 6812258158995276373235, -2593144570703928361413, 8240295579200338433020, -3414222771688312515673, 6543673614099079087367, -4976572366659126734610, 708358493412891646493, -2792658419729756849114, -7283338940472619593362, 9654084728243676209796, -13695001006905689137604, 23951348583477968350806, -17190701216785552226058, 3861094596024816864998, 405482334997233382966, -130663443533650933637, -17772336072373294334, -1404598462558899341, 44029396977986455, 14514641891519788, 1025549558119928, 33736885923606, 451865804321, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 177),
  ([-106907826669944994763681619, -3294482737494419774660637, 117760035227272728804957028, -19466391490683992939449413, -28200644800285278039164044, 2386394056372594503257281, 8224402828878776940485222, 120735559714056778833908, -968637821281106330650864, 34709952722897900604988, -7343326945909592232027, -1812274993137142260533, -3512206579953518158085, 1396889216892074186510, -2081042558509639763674, 3094474592578106980201, -1430996843210716542694, 4044314324816791373017, -1296965900470884136944, 3338961285995764192212, -1519014072393145914608, 22049858107960455398, -354744714647576876342, -5007939912063040241829, 5288777860608760680692, -8049999063810487588023, 11848891658028682990419, -6059275060272346577625, -153823785736458363940, 766232531499454710498, -81201153853448108466, -14942692227940132573, -1823370047363915683, -60882405028649897, 4629941509006032, 515438440731498, 19405900425309, 278123354669, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 165)
]

def tildeU49_list : List (List ℤ × ℕ) := [
  ([-8822553714767255530321337240, 8771616318671006258150744243, -1770704838247881038454041810, 743219109609649398966453905, 312215410046498366196903960, 194975038986337638041625952, 136263047849645607151356188, 102605710070796052693927170, 75304175637513067801402410, 56163840772999792033493069, 42920928440859929137663534, 33001365579114345872230290, 25137059733848101201892376, 19584950307501792931748805, 15980840514589703348107966, 12177880150334235478037124, 10508531238831219142382755, 7846397549955276316648108, 6883573735379858280830029, 5481123809374042676844414, 4283019198305081420901859, 4110809380432778939450120, 2793879454290225126527024, 2730615609768564045138630, 2418307401796988918905264, 1502382792808611776232541, 1685834460996405956572890, 1479112043660557957955507, 544428711474554347092481, 16604412252860232718031, -55288966858005967817747, -39319758890997789149946, -28916265143033894811547, -20266805262087757012938, -15430912646315543983297, -11429003112570922144770, -7303223978524941151285, -5697513490246675555154, -4642073324539592137103, -2512777931317667456006, -781105967239472390534, -136584609714561239554, -15987700106847341004, -1980845161345700498, -182621674270607277, -11939544056739110, -546550818205276, -16797379156443, -313178521384, -2687286681, 0, 0], 5782),
  ([-465267303233661691488860188, 432775804731508539633574221, -56298324247779008616238309, 27820536059617971920926589, 14723769862373337608282693, 10537280263931375754265213, 12834510494283582506451788, 3208437978566121055645579, 2990683328728227457467630, 3978584393046121121943001, 2730072362765833348259296, 2074359303353970327427048, 1602341074140485181626651, 1246600940216144715742181, 1008235878420262771622064, 773150863603471464457394, 657192893309892305861729, 496249047414979504389954, 428138950478298831468350, 342269342132228387294347, 268689001142142189512837, 251447253395969694574000, 176362062331213872890254, 166931443548410404111889, 146759089642219360491827, 95178590734754968297754, 101035192995228359551875, 87791934401717103545323, 36489798127953106891711, 6246295214098361003765, 394330848050386879089, 73176257500967878914, 10413181730609966903, 1055955838303671837, 72458798925153788, 3228429447628379, 84798660814104, 1001485528506, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 258),
  ([-162552723695745298379847925, 148262333439736989794657906, 57896078904850925902690583, -63631649798700917199910748, 1202871524882605497387515, 16728141807975694491679028, 5174894361352696265611782, -2080394770294261568702107, -1099981299795022265517448, -90757259235512161594761, -40861478248525261293676, 2503689071755833126051, 17654837372554150231767, 25073388342735796390165, 26429793210992814755585, 23320163835640053616176, 24146735040764843706105, 17629995545180801803417, 19042495217760456528461, 13912627592211251877267, 12623002351866363130378, 12600574244469370867372, 7471555992467581139919, 9777244805864277707581, 7240004723431404629719, 4083211041997175059533, 6586167949690692298314, 4225789529852714837311, -469457659903521814040, -1300727741865302102563, -440010021823244020812, -58449850325592761792, -4259972219988408991, -113057730820367360, 5103412410482279, 533507372147747, 18101151959904, 236838020335, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 179),
  ([-75621895665510675131063662, -76962916670673887074630389, 267331794780303327467694470, -150241507032703946338469313, 11872144506402826014007158, 17261743673355217474710473, 4464920606599448993110926, -1713240201971005804899330, 33296051469699807346953, 961314553688260183165355, 581677408731290810907748, 429379802981482411415060, 327941292302179596618218, 253901331258761721199028, 204697299636416685676549, 156810188932563070635237, 133111480501748228893635, 100470260753468190314958, 86679852710042046648717, 69210803661858893271771, 54409855216197221723468, 50837281058098007022393, 35669805560675862113157, 33810008435984856830422, 29628634494463068122501, 19262010435971997752856, 20466640170722614105972, 17677964993188248469015, 7308675772730581476242, 1265212210682464466529, 100550113727282328630, 24184572495885438180, 4275670428030998289, 536363082098475652, 40606344895689975, 1847698428016171, 47880874261996, 550336154957, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 400),
  ([-59755016654743678226602778, -70570691692054816195013710, 236741214430279116446676581, -127850909477193256488351041, 7349605752953225547628342, 10677377096830439993358670, 1706796428038469071385809, -252399021621389503999086, 321576540325859779897743, 379684093568627219397744, 266176835058914193484442, 204008736171630934744017, 158243827071256563149008, 123432675261439959476244, 99960094666097335245605, 76745291966457768599979, 65266604544699546702945, 49313876562878142258884, 42567824103448096728312, 34024765421109791993341, 26744393142393575307711, 25001765638679404867249, 17559703813747019040527, 16619473132413750176049, 14587319914877197014087, 9491343586407512157661, 10046579663510556919232, 8692375554174303756188, 3614488636392324355872, 623487193217079522379, 36659037511605679410, 4077508712349261394, 237060748914058253, 62292151987752069, 6301813442391324, 304899845409590, 7735192262805, 83963307119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 357)
]

theorem computeTildeFU_49_eq :
    computeTildeFU_gen cg49 cphis49 cHF0_49 cHF_49 cHU0_49 cHU_49 9 52 140 =
      (tildeF49_list, tildeU49_list) := by decide +kernel

def tildeF49_data (p : Fin 5) : List ℤ × ℕ :=
  tildeF49_list.getD p.1 ([], 0)

def tildeU49_data (q : Fin 5) : List ℤ × ℕ :=
  tildeU49_list.getD q.1 ([], 0)

private lemma computeTildeListFromPM_getD_zero (nRows : ℕ) (pB pA : ℤ) (q : ℕ)
    (pmG : PackedMat) (pmGP : Fin 4 → PackedMat)
    (revH0 : List ℤ × ℕ) (revH : Fin 4 → List ℤ × ℕ) :
    (computeTildeListFromPM nRows pB pA q pmG pmGP revH0 revH).getD 0 ([], 0) =
      let c0 := fastApplyPM nRows pmG revH0
      let csum := fastSumFin4 (fun a => fastApplyPM nRows (pmGP a) (revH a))
      let r0 := fastTubeAddZ c0 (fastTubeDivNat 49 csum)
      sAffineTube pB pA q r0.1 r0.2 := rfl

private lemma computeTildeListFromPM_getD_succ (nRows : ℕ) (pB pA : ℤ) (q : ℕ)
    (pmG : PackedMat) (pmGP : Fin 4 → PackedMat)
    (revH0 : List ℤ × ℕ) (revH : Fin 4 → List ℤ × ℕ) (a : Fin 4) :
    (computeTildeListFromPM nRows pB pA q pmG pmGP revH0 revH).getD a.succ.1 ([], 0) =
      let ra := fastTubeDivNat 49 (fastApplyPM nRows pmG (revH a))
      sAffineTube pB pA q ra.1 ra.2 := by
  fin_cases a <;> rfl

private lemma inChebTube_computeTildeFU_F (cg : List ℤ) (cphis : Fin 4 → List ℤ)
    (cHF0 : List ℤ) (cHF : Fin 4 → List ℤ) (cHU0 : List ℤ) (cHU : Fin 4 → List ℤ)
    (nCols nRows padSh : ℕ) (p : Fin 5) :
    let out := ((computeTildeFU_gen cg cphis cHF0 cHF cHU0 cHU nCols nRows padSh).1).getD p.1 ([], 0)
    InChebTube 88 β49 out.1 out.2
      (erasedTagCoeff 49 α49 (evalChebScaled 54 α49 cg) (fun a => evalChebScaled 54 α49 (cphis a))
        (evalChebScaled 54 α49 cHF0) (fun a => evalChebScaled 54 α49 (cHF a)) p) := by
  dsimp only [computeTildeFU_gen]
  simp only [forcePM_eq, optBind_some]
  have hgp : mkVec4
      (fastBuildPackedMat (sCgphi88 cg (cphis 0)).1 (sCgphi88 cg (cphis 0)).2
        (l1OfTube88_49 (sCgphi88 cg (cphis 0)).1 (sCgphi88 cg (cphis 0)).2) nCols nRows padSh)
      (fastBuildPackedMat (sCgphi88 cg (cphis 1)).1 (sCgphi88 cg (cphis 1)).2
        (l1OfTube88_49 (sCgphi88 cg (cphis 1)).1 (sCgphi88 cg (cphis 1)).2) nCols nRows padSh)
      (fastBuildPackedMat (sCgphi88 cg (cphis 2)).1 (sCgphi88 cg (cphis 2)).2
        (l1OfTube88_49 (sCgphi88 cg (cphis 2)).1 (sCgphi88 cg (cphis 2)).2) nCols nRows padSh)
      (fastBuildPackedMat (sCgphi88 cg (cphis 3)).1 (sCgphi88 cg (cphis 3)).2
        (l1OfTube88_49 (sCgphi88 cg (cphis 3)).1 (sCgphi88 cg (cphis 3)).2) nCols nRows padSh) =
      fun a => fastBuildPackedMat (sCgphi88 cg (cphis a)).1 (sCgphi88 cg (cphis a)).2
        (l1OfTube88_49 (sCgphi88 cg (cphis a)).1 (sCgphi88 cg (cphis a)).2) nCols nRows padSh := by
    funext a; fin_cases a <;> rfl
  rw [hgp]
  have hg : Continuous (evalChebScaled 54 α49 cg) := continuous_evalChebScaled 54 α49 cg
  have hφ : ∀ a, Continuous (evalChebScaled 54 α49 (cphis a)) :=
    fun a => continuous_evalChebScaled 54 α49 (cphis a)
  have hH0 : Continuous (evalChebScaled 54 α49 cHF0) := continuous_evalChebScaled 54 α49 cHF0
  have hH : ∀ a, Continuous (evalChebScaled 54 α49 (cHF a)) :=
    fun a => continuous_evalChebScaled 54 α49 (cHF a)
  have hrev_z : ∀ w : ℝ, 2 * ((α49 - w) / α49) - 1 =
      (((0 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * (2 * (w / α49) - 1)) / ((1 : ℕ) : ℝ) := by
    intro w; unfold α49; push_cast; ring
  have hLF_mem : ∀ τ ∈ Icc 0 β49, α49 - τ ∈ Icc 0 α49 := by
    intro τ hτ; unfold α49 at *; unfold β49 at *; constructor <;> linarith [hτ.1, hτ.2]
  have hLF_z : ∀ τ : ℝ, 2 * ((α49 - τ) / α49) - 1 =
      (((7 : ℤ) : ℝ) + ((-59 : ℤ) : ℝ) * (2 * (τ / β49) - 1)) / ((66 : ℕ) : ℝ) := by
    intro τ; unfold α49 β49; push_cast; ring
  have hg88 := inChebTube_promote54To88 α49 cg
  have hrev0 : InChebTube 88 α49
      (sAffineTube 0 (-1) 1 (promote54To88 cHF0) 0).1
      (sAffineTube 0 (-1) 1 (promote54To88 cHF0) 0).2
      (fun w => evalChebScaled 54 α49 cHF0 (α49 - w)) :=
    inChebTube_congr_fn
      (inChebTube_sAffineTube_poly 88 α49 α49_pos 0 (-1) zero_lt_one
        (promote54To88 cHF0) (L := fun w => α49 - w) (by fun_prop) hrev_z)
      (by ext w; rw [evalChebScaled_promote54To88])
  have hreva : ∀ a : Fin 4, InChebTube 88 α49
      (sAffineTube 0 (-1) 1 (promote54To88 (cHF a)) 0).1
      (sAffineTube 0 (-1) 1 (promote54To88 (cHF a)) 0).2
      (fun w => evalChebScaled 54 α49 (cHF a) (α49 - w)) := fun a =>
    inChebTube_congr_fn
      (inChebTube_sAffineTube_poly 88 α49 α49_pos 0 (-1) zero_lt_one
        (promote54To88 (cHF a)) (L := fun w => α49 - w) (by fun_prop) hrev_z)
      (by ext w; rw [evalChebScaled_promote54To88])
  refine Fin.cases ?_ (fun a => ?_) p
  · change InChebTube 88 β49
      ((computeTildeListFromPM nRows 7 (-59) 66 _ _ _ _).getD 0 ([], 0)).1
      ((computeTildeListFromPM nRows 7 (-59) 66 _ _ _ _).getD 0 ([], 0)).2 _
    rw [computeTildeListFromPM_getD_zero]
    have hc0 := inChebTube_fastApplyPM nCols nRows padSh
      hg88 (l1_bound_of_inChebTube88_49 hg88) hrev0
    have hcsum := inChebTube_fastSumFin4
      (fun a => fastApplyPM nRows
        (fastBuildPackedMat (sCgphi88 cg (cphis a)).1 (sCgphi88 cg (cphis a)).2
          (l1OfTube88_49 (sCgphi88 cg (cphis a)).1 (sCgphi88 cg (cphis a)).2) nCols nRows padSh)
        (sAffineTube 0 (-1) 1 (promote54To88 (cHF a)) 0))
      (fun a r => conv0 (fun u => evalChebScaled 54 α49 cg u * evalChebScaled 54 α49 (cphis a) u)
        (fun w => evalChebScaled 54 α49 (cHF a) (α49 - w)) r)
      (fun a => inChebTube_fastApplyPM nCols nRows padSh
        (inChebTube_sCgphi88 cg cphis a)
        (l1_bound_of_inChebTube88_49 (inChebTube_sCgphi88 cg cphis a)) (hreva a))
    have hr0 := inChebTube_fastTubeAddZ hc0
      (inChebTube_fastTubeDivNat α49_pos (by norm_num : 0 < 49) hcsum)
    have haff := inChebTube_sAffineTube 88 β49_pos 7 (-59) (by norm_num : 0 < 66)
      hr0 (L := fun w => α49 - w) (by fun_prop) hLF_mem hLF_z
    have hfn : (fun τ =>
        conv0 (evalChebScaled 54 α49 cg) (fun w => evalChebScaled 54 α49 cHF0 (α49 - w)) (α49 - τ) +
          (((49 : ℕ) : ℝ)⁻¹) * ∑ a : Fin 4,
            conv0 (fun u => evalChebScaled 54 α49 cg u * evalChebScaled 54 α49 (cphis a) u)
              (fun w => evalChebScaled 54 α49 (cHF a) (α49 - w)) (α49 - τ)) =
        erasedTagCoeff 49 α49 (evalChebScaled 54 α49 cg) (fun a => evalChebScaled 54 α49 (cphis a))
          (evalChebScaled 54 α49 cHF0) (fun a => evalChebScaled 54 α49 (cHF a)) 0 := by
      ext τ; exact (erasedTagCoeff_zero_eq_conv0 49 α49 hg hφ hH0 hH τ).symm
    exact inChebTube_congr_fn haff hfn
  · rw [computeTildeListFromPM_getD_succ]
    have hca := inChebTube_fastTubeDivNat α49_pos (by norm_num : 0 < 49)
      (inChebTube_fastApplyPM nCols nRows padSh
        hg88 (l1_bound_of_inChebTube88_49 hg88) (hreva a))
    have haff := inChebTube_sAffineTube 88 β49_pos 7 (-59) (by norm_num : 0 < 66)
      hca (L := fun w => α49 - w) (by fun_prop) hLF_mem hLF_z
    have hfn : (fun τ => (((49 : ℕ) : ℝ)⁻¹) *
        conv0 (evalChebScaled 54 α49 cg) (fun w => evalChebScaled 54 α49 (cHF a) (α49 - w)) (α49 - τ)) =
        erasedTagCoeff 49 α49 (evalChebScaled 54 α49 cg) (fun b => evalChebScaled 54 α49 (cphis b))
          (evalChebScaled 54 α49 cHF0) (fun b => evalChebScaled 54 α49 (cHF b)) a.succ := by
      ext τ
      exact (erasedTagCoeff_succ_eq_conv0 49 α49 (evalChebScaled 54 α49 cg)
        (fun b => evalChebScaled 54 α49 (cphis b)) (evalChebScaled 54 α49 cHF0)
        (fun b => evalChebScaled 54 α49 (cHF b)) a τ).symm
    exact inChebTube_congr_fn haff hfn

private lemma inChebTube_computeTildeFU_U (cg : List ℤ) (cphis : Fin 4 → List ℤ)
    (cHF0 : List ℤ) (cHF : Fin 4 → List ℤ) (cHU0 : List ℤ) (cHU : Fin 4 → List ℤ)
    (nCols nRows padSh : ℕ) (q : Fin 5) :
    let out := ((computeTildeFU_gen cg cphis cHF0 cHF cHU0 cHU nCols nRows padSh).2).getD q.1 ([], 0)
    InChebTube 88 β49 out.1 out.2
      (erasedTagCoeff 49 β49 (evalChebScaled 54 α49 cg) (fun a => evalChebScaled 54 α49 (cphis a))
        (evalChebScaled 54 β49 cHU0) (fun a => evalChebScaled 54 β49 (cHU a)) q) := by
  dsimp only [computeTildeFU_gen]
  simp only [forcePM_eq, optBind_some]
  have hgp : mkVec4
      (fastBuildPackedMat (sCgphi88 cg (cphis 0)).1 (sCgphi88 cg (cphis 0)).2
        (l1OfTube88_49 (sCgphi88 cg (cphis 0)).1 (sCgphi88 cg (cphis 0)).2) nCols nRows padSh)
      (fastBuildPackedMat (sCgphi88 cg (cphis 1)).1 (sCgphi88 cg (cphis 1)).2
        (l1OfTube88_49 (sCgphi88 cg (cphis 1)).1 (sCgphi88 cg (cphis 1)).2) nCols nRows padSh)
      (fastBuildPackedMat (sCgphi88 cg (cphis 2)).1 (sCgphi88 cg (cphis 2)).2
        (l1OfTube88_49 (sCgphi88 cg (cphis 2)).1 (sCgphi88 cg (cphis 2)).2) nCols nRows padSh)
      (fastBuildPackedMat (sCgphi88 cg (cphis 3)).1 (sCgphi88 cg (cphis 3)).2
        (l1OfTube88_49 (sCgphi88 cg (cphis 3)).1 (sCgphi88 cg (cphis 3)).2) nCols nRows padSh) =
      fun a => fastBuildPackedMat (sCgphi88 cg (cphis a)).1 (sCgphi88 cg (cphis a)).2
        (l1OfTube88_49 (sCgphi88 cg (cphis a)).1 (sCgphi88 cg (cphis a)).2) nCols nRows padSh := by
    funext a; fin_cases a <;> rfl
  rw [hgp]
  have hg : Continuous (evalChebScaled 54 α49 cg) := continuous_evalChebScaled 54 α49 cg
  have hφ : ∀ a, Continuous (evalChebScaled 54 α49 (cphis a)) :=
    fun a => continuous_evalChebScaled 54 α49 (cphis a)
  have hH0 : Continuous (evalChebScaled 54 β49 cHU0) := continuous_evalChebScaled 54 β49 cHU0
  have hH : ∀ a, Continuous (evalChebScaled 54 β49 (cHU a)) :=
    fun a => continuous_evalChebScaled 54 β49 (cHU a)
  have hrev_z : ∀ w : ℝ, 2 * ((β49 - w) / β49) - 1 =
      (((-7 : ℤ) : ℝ) + ((-66 : ℤ) : ℝ) * (2 * (w / α49) - 1)) / ((59 : ℕ) : ℝ) := by
    intro w; unfold α49 β49; push_cast; ring
  have hLU_mem : ∀ τ ∈ Icc 0 β49, β49 - τ ∈ Icc 0 α49 := by
    intro τ hτ; unfold α49 at *; unfold β49 at *; constructor <;> linarith [hτ.1, hτ.2]
  have hLU_z : ∀ τ : ℝ, 2 * ((β49 - τ) / α49) - 1 =
      (((-7 : ℤ) : ℝ) + ((-59 : ℤ) : ℝ) * (2 * (τ / β49) - 1)) / ((66 : ℕ) : ℝ) := by
    intro τ; unfold α49 β49; push_cast; ring
  have hg88 := inChebTube_promote54To88 α49 cg
  have hrev0 : InChebTube 88 α49
      (sAffineTube (-7) (-66) 59 (promote54To88 cHU0) 0).1
      (sAffineTube (-7) (-66) 59 (promote54To88 cHU0) 0).2
      (fun w => evalChebScaled 54 β49 cHU0 (β49 - w)) :=
    inChebTube_congr_fn
      (inChebTube_sAffineTube_poly 88 β49 α49_pos (-7) (-66) (by norm_num : 0 < 59)
        (promote54To88 cHU0) (L := fun w => β49 - w) (by fun_prop) hrev_z)
      (by ext w; rw [evalChebScaled_promote54To88])
  have hreva : ∀ a : Fin 4, InChebTube 88 α49
      (sAffineTube (-7) (-66) 59 (promote54To88 (cHU a)) 0).1
      (sAffineTube (-7) (-66) 59 (promote54To88 (cHU a)) 0).2
      (fun w => evalChebScaled 54 β49 (cHU a) (β49 - w)) := fun a =>
    inChebTube_congr_fn
      (inChebTube_sAffineTube_poly 88 β49 α49_pos (-7) (-66) (by norm_num : 0 < 59)
        (promote54To88 (cHU a)) (L := fun w => β49 - w) (by fun_prop) hrev_z)
      (by ext w; rw [evalChebScaled_promote54To88])
  refine Fin.cases ?_ (fun a => ?_) q
  · change InChebTube 88 β49
      ((computeTildeListFromPM nRows (-7) (-59) 66 _ _ _ _).getD 0 ([], 0)).1
      ((computeTildeListFromPM nRows (-7) (-59) 66 _ _ _ _).getD 0 ([], 0)).2 _
    rw [computeTildeListFromPM_getD_zero]
    have hc0 := inChebTube_fastApplyPM nCols nRows padSh
      hg88 (l1_bound_of_inChebTube88_49 hg88) hrev0
    have hcsum := inChebTube_fastSumFin4
      (fun a => fastApplyPM nRows
        (fastBuildPackedMat (sCgphi88 cg (cphis a)).1 (sCgphi88 cg (cphis a)).2
          (l1OfTube88_49 (sCgphi88 cg (cphis a)).1 (sCgphi88 cg (cphis a)).2) nCols nRows padSh)
        (sAffineTube (-7) (-66) 59 (promote54To88 (cHU a)) 0))
      (fun a r => conv0 (fun u => evalChebScaled 54 α49 cg u * evalChebScaled 54 α49 (cphis a) u)
        (fun w => evalChebScaled 54 β49 (cHU a) (β49 - w)) r)
      (fun a => inChebTube_fastApplyPM nCols nRows padSh
        (inChebTube_sCgphi88 cg cphis a)
        (l1_bound_of_inChebTube88_49 (inChebTube_sCgphi88 cg cphis a)) (hreva a))
    have hr0 := inChebTube_fastTubeAddZ hc0
      (inChebTube_fastTubeDivNat α49_pos (by norm_num : 0 < 49) hcsum)
    have haff := inChebTube_sAffineTube 88 β49_pos (-7) (-59) (by norm_num : 0 < 66)
      hr0 (L := fun w => β49 - w) (by fun_prop) hLU_mem hLU_z
    have hfn : (fun τ =>
        conv0 (evalChebScaled 54 α49 cg) (fun w => evalChebScaled 54 β49 cHU0 (β49 - w)) (β49 - τ) +
          (((49 : ℕ) : ℝ)⁻¹) * ∑ a : Fin 4,
            conv0 (fun u => evalChebScaled 54 α49 cg u * evalChebScaled 54 α49 (cphis a) u)
              (fun w => evalChebScaled 54 β49 (cHU a) (β49 - w)) (β49 - τ)) =
        erasedTagCoeff 49 β49 (evalChebScaled 54 α49 cg) (fun a => evalChebScaled 54 α49 (cphis a))
          (evalChebScaled 54 β49 cHU0) (fun a => evalChebScaled 54 β49 (cHU a)) 0 := by
      ext τ; exact (erasedTagCoeff_zero_eq_conv0 49 β49 hg hφ hH0 hH τ).symm
    exact inChebTube_congr_fn haff hfn
  · rw [computeTildeListFromPM_getD_succ]
    have hca := inChebTube_fastTubeDivNat α49_pos (by norm_num : 0 < 49)
      (inChebTube_fastApplyPM nCols nRows padSh
        hg88 (l1_bound_of_inChebTube88_49 hg88) (hreva a))
    have haff := inChebTube_sAffineTube 88 β49_pos (-7) (-59) (by norm_num : 0 < 66)
      hca (L := fun w => β49 - w) (by fun_prop) hLU_mem hLU_z
    have hfn : (fun τ => (((49 : ℕ) : ℝ)⁻¹) *
        conv0 (evalChebScaled 54 α49 cg) (fun w => evalChebScaled 54 β49 (cHU a) (β49 - w)) (β49 - τ)) =
        erasedTagCoeff 49 β49 (evalChebScaled 54 α49 cg) (fun b => evalChebScaled 54 α49 (cphis b))
          (evalChebScaled 54 β49 cHU0) (fun b => evalChebScaled 54 β49 (cHU b)) a.succ := by
      ext τ
      exact (erasedTagCoeff_succ_eq_conv0 49 β49 (evalChebScaled 54 α49 cg)
        (fun b => evalChebScaled 54 α49 (cphis b)) (evalChebScaled 54 β49 cHU0)
        (fun b => evalChebScaled 54 β49 (cHU b)) a τ).symm
    exact inChebTube_congr_fn haff hfn

theorem inChebTube_tildeF49_data (p : Fin 5) :
    InChebTube 88 β49 (tildeF49_data p).1 (tildeF49_data p).2
      (erasedTagCoeff 49 α49 g49 φ49
        (evalChebScaled 54 α49 cHF0_49) (fun a => evalChebScaled 54 α49 (cHF_49 a)) p) :=
  inChebTube_of_pair_eq
    (congrArg (fun pr => pr.1.getD p.1 ([], 0)) computeTildeFU_49_eq)
    (inChebTube_computeTildeFU_F cg49 cphis49 cHF0_49 cHF_49 cHU0_49 cHU_49 9 52 140 p)

theorem inChebTube_tildeU49_data (q : Fin 5) :
    InChebTube 88 β49 (tildeU49_data q).1 (tildeU49_data q).2
      (erasedTagCoeff 49 β49 g49 φ49
        (evalChebScaled 54 β49 cHU0_49) (fun a => evalChebScaled 54 β49 (cHU_49 a)) q) :=
  inChebTube_of_pair_eq
    (congrArg (fun pr => pr.2.getD q.1 ([], 0)) computeTildeFU_49_eq)
    (inChebTube_computeTildeFU_U cg49 cphis49 cHF0_49 cHF_49 cHU0_49 cHU_49 9 52 140 q)

end TruthMines.UnconditionalPrimeGaps
