import TruthMines.UnconditionalPrimeGaps.Probe12BandTubes

/-!
# Higher-Degree Certified Global 1D Chebyshev Tubes for `probeH49.bandDeriv` and `probeL49.bandDeriv`

Certifies tighter global `S = 88` Chebyshev tubes for the three derivative channels
(`deg 140` for `probeH49.bandDeriv` on `[0, LHH49]`, `deg 88` for `probeL49.bandDeriv` on
`[0, LHH49]`, and `deg 104` for `probeL49.bandDeriv` on `[0, LLL49]`) via bit-packed
Clenshaw panel verification (`bitAffineTubeChecked W`).
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Set

namespace TruthMines.UnconditionalPrimeGaps

def checkPanelEpsLoopW (W M N : ℕ) (csLoc : List ℤ) (epsLoc : ℕ) (csGlob : List ℤ)
    (epsTarget : ℕ) : ℕ → Bool
  | 0 => true
  | rem + 1 =>
      let m := N - (rem + 1)
      let pBg : ℤ := (2 * (m : ℤ) + 1) - (N : ℤ)
      let gRes := bitAffineTubeChecked W pBg N csGlob 0
      if m < M then
        let pBl : ℤ := (2 * (m : ℤ) + 1) - (M : ℤ)
        let lRes := bitAffineTubeChecked 200 pBl M csLoc epsLoc
        let diff := fastTubeAddZ lRes.2 (fastTubeScaleZ (-1) gRes.2)
        if gRes.1 && lRes.1 && Nat.ble (chebL1Nat diff.1 + diff.2) epsTarget then
          checkPanelEpsLoopW W M N csLoc epsLoc csGlob epsTarget rem
        else
          false
      else
        if gRes.1 && Nat.ble (chebL1Nat gRes.2.1 + gRes.2.2) epsTarget then
          checkPanelEpsLoopW W M N csLoc epsLoc csGlob epsTarget rem
        else
          false

private lemma checkPanelEpsLoopW_true_at (W M N : ℕ) (csLoc : List ℤ) (epsLoc : ℕ) (csGlob : List ℤ)
    (epsTarget : ℕ) :
    ∀ rem : ℕ, rem ≤ N →
      checkPanelEpsLoopW W M N csLoc epsLoc csGlob epsTarget rem = true →
      ∀ m : ℕ, N - rem ≤ m → m < N →
        let pBg : ℤ := (2 * (m : ℤ) + 1) - (N : ℤ)
        let gRes := bitAffineTubeChecked W pBg N csGlob 0
        if m < M then
          let pBl : ℤ := (2 * (m : ℤ) + 1) - (M : ℤ)
          let lRes := bitAffineTubeChecked 200 pBl M csLoc epsLoc
          let diff := fastTubeAddZ lRes.2 (fastTubeScaleZ (-1) gRes.2)
          gRes.1 = true ∧ lRes.1 = true ∧ chebL1Nat diff.1 + diff.2 ≤ epsTarget
        else
          gRes.1 = true ∧ chebL1Nat gRes.2.1 + gRes.2.2 ≤ epsTarget
  | 0, _, _, m, hm1, hm2 => by omega
  | rem + 1, hrem, hok, m, hm1, hm2 => by
      unfold checkPanelEpsLoopW at hok
      set m0 := N - (rem + 1)
      by_cases hm0_lt : m0 < M
      · simp only [hm0_lt, ↓reduceIte] at hok
        by_cases hc : ((bitAffineTubeChecked W (2 * ↑m0 + 1 - ↑N) N csGlob 0).1 &&
            (bitAffineTubeChecked 200 (2 * ↑m0 + 1 - ↑M) M csLoc epsLoc).1 &&
            Nat.ble (chebL1Nat (fastTubeAddZ (bitAffineTubeChecked 200 (2 * ↑m0 + 1 - ↑M) M csLoc epsLoc).2
              (fastTubeScaleZ (-1) (bitAffineTubeChecked W (2 * ↑m0 + 1 - ↑N) N csGlob 0).2)).1 +
              (fastTubeAddZ (bitAffineTubeChecked 200 (2 * ↑m0 + 1 - ↑M) M csLoc epsLoc).2
              (fastTubeScaleZ (-1) (bitAffineTubeChecked W (2 * ↑m0 + 1 - ↑N) N csGlob 0).2)).2) epsTarget) = true
        · simp only [hc, ↓reduceIte] at hok
          by_cases hmeq : m = m0
          · subst hmeq
            simp only [hm0_lt, ↓reduceIte]
            simp only [Bool.and_eq_true, Nat.ble_eq] at hc
            exact ⟨hc.1.1, hc.1.2, hc.2⟩
          · exact checkPanelEpsLoopW_true_at W M N csLoc epsLoc csGlob epsTarget
              rem (by omega) hok m (by omega) hm2
        · simp [hc] at hok
      · simp only [hm0_lt, ↓reduceIte] at hok
        by_cases hc : ((bitAffineTubeChecked W (2 * ↑m0 + 1 - ↑N) N csGlob 0).1 &&
            Nat.ble (chebL1Nat (bitAffineTubeChecked W (2 * ↑m0 + 1 - ↑N) N csGlob 0).2.1 +
              (bitAffineTubeChecked W (2 * ↑m0 + 1 - ↑N) N csGlob 0).2.2) epsTarget) = true
        · simp only [hc, ↓reduceIte] at hok
          by_cases hmeq : m = m0
          · subst hmeq
            simp only [hm0_lt, ↓reduceIte]
            simp only [Bool.and_eq_true, Nat.ble_eq] at hc
            exact hc
          · exact checkPanelEpsLoopW_true_at W M N csLoc epsLoc csGlob epsTarget
              rem (by omega) hok m (by omega) hm2
        · simp [hc] at hok

private lemma panel_affine_z_hi {K : ℕ} (hK : 0 < K) (m : ℕ) (x : ℝ) :
    2 * (((m : ℝ) * hPan49 + x) / ((K : ℝ) * hPan49)) - 1 =
      ((((2 * (m : ℤ) + 1) - (K : ℤ) : ℤ) : ℝ) + (2 * (x / hPan49) - 1)) /
        (K : ℝ) := by
  have hh : hPan49 ≠ 0 := hPan49_pos.ne'
  have hKR : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  push_cast
  field_simp [hh, hKR]
  ring

theorem inChebTube_of_uniformPanelsW
    {W M N : ℕ} (hM : 0 < M) (hMN : M ≤ N)
    {csLoc : List ℤ} {epsLoc : ℕ} {csGlob : List ℤ}
    {epsTarget : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f)
    (hf_loc : InChebTube 88 ((M : ℝ) * hPan49) csLoc epsLoc f)
    (hf_zero : ∀ l : ℝ, (M : ℝ) * hPan49 ≤ l → f l = 0)
    (hok : checkPanelEpsLoopW W M N csLoc epsLoc csGlob epsTarget N = true) :
    InChebTube 88 ((N : ℝ) * hPan49) csGlob epsTarget f := by
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  have hpan := checkPanelEpsLoopW_true_at W M N csLoc epsLoc csGlob epsTarget N le_rfl hok
  have hpan_active : ∀ m < M, ∀ x ∈ Icc 0 hPan49,
      |f ((m : ℝ) * hPan49 + x) - evalChebScaled 88 ((N : ℝ) * hPan49) csGlob ((m : ℝ) * hPan49 + x)| ≤
        (epsTarget : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
    intro m hmM x hx
    have hmN : m < N := lt_of_lt_of_le hmM hMN
    have hpm := hpan m (by omega) hmN
    simp only [hmM, ↓reduceIte] at hpm
    rcases hpm with ⟨hg_ok, hl_ok, herr_le⟩
    let L : ℝ → ℝ := fun t => (m : ℝ) * hPan49 + t
    have hL_cont : Continuous L := continuous_const.add continuous_id
    have hL_mem : ∀ t ∈ Icc 0 hPan49, L t ∈ Icc 0 ((M : ℝ) * hPan49) := by
      intro t ht
      have hm1 : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hmM)
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      exact ⟨by nlinarith [ht.1, hPan49_pos], by nlinarith [ht.2, hm1, hPan49_pos]⟩
    have hlTube := inChebTube_bitAffineTube 88 200 hPan49_pos ((2 * (m : ℤ) + 1) - (M : ℤ)) hM
      hf_loc hL_cont hL_mem (panel_affine_z_hi hM m) hl_ok
    have hgTube := inChebTube_bitAffineTube_poly 88 W ((N : ℝ) * hPan49) hPan49_pos
      ((2 * (m : ℤ) + 1) - (N : ℤ)) hN csGlob hL_cont (panel_affine_z_hi hN m) hg_ok
    have hdiffTube := inChebTube_fastTubeAddZ hlTube (inChebTube_fastTubeScaleZ (-1) hgTube)
    have hdiff_sup := hdiffTube.sup_le hPan49_pos hx
    have hfn_eq : f (L x) + ((-1 : ℤ) : ℝ) * evalChebScaled 88 ((N : ℝ) * hPan49) csGlob (L x) =
        f ((m : ℝ) * hPan49 + x) - evalChebScaled 88 ((N : ℝ) * hPan49) csGlob ((m : ℝ) * hPan49 + x) := by
      dsimp [L]; push_cast; ring
    rw [hfn_eq] at hdiff_sup
    exact hdiff_sup.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr herr_le) (by positivity))
  have hpan_tail : ∀ m, M ≤ m → m < N → ∀ x ∈ Icc 0 hPan49,
      |f ((m : ℝ) * hPan49 + x) - evalChebScaled 88 ((N : ℝ) * hPan49) csGlob ((m : ℝ) * hPan49 + x)| ≤
        (epsTarget : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
    intro m hmM hmN x hx
    have hpm := hpan m (by omega) hmN
    have hnot : ¬ (m < M) := not_lt.mpr hmM
    simp only [hnot, ↓reduceIte] at hpm
    rcases hpm with ⟨hg_ok, herr_le⟩
    let L : ℝ → ℝ := fun t => (m : ℝ) * hPan49 + t
    have hL_cont : Continuous L := continuous_const.add continuous_id
    have hgTube := inChebTube_bitAffineTube_poly 88 W ((N : ℝ) * hPan49) hPan49_pos
      ((2 * (m : ℤ) + 1) - (N : ℤ)) hN csGlob hL_cont (panel_affine_z_hi hN m) hg_ok
    have hg_sup := hgTube.sup_le hPan49_pos hx
    have hge : (M : ℝ) * hPan49 ≤ (m : ℝ) * hPan49 + x := by
      have hmR : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmM
      nlinarith [hx.1, hPan49_pos]
    rw [hf_zero _ hge, zero_sub, abs_neg]
    exact hg_sup.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr herr_le) (by positivity))
  refine ⟨hf_cont, fun t ht => ?_⟩
  have hdiv0 : 0 ≤ t / hPan49 := div_nonneg ht.1 hPan49_pos.le
  have hdivN : t / hPan49 ≤ (N : ℝ) := (div_le_iff₀ hPan49_pos).2 ht.2
  by_cases htop : t = (N : ℝ) * hPan49
  · have hm_lt : N - 1 < N := by omega
    have heq : t = ((N - 1 : ℕ) : ℝ) * hPan49 + hPan49 := by
      rw [htop, Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one]; ring
    rw [heq]
    by_cases hmM : N - 1 < M
    · exact hpan_active (N - 1) hmM hPan49 ⟨hPan49_pos.le, le_rfl⟩
    · exact hpan_tail (N - 1) (not_lt.mp hmM) hm_lt hPan49 ⟨hPan49_pos.le, le_rfl⟩
  · have ht_lt : t < (N : ℝ) * hPan49 := lt_of_le_of_ne ht.2 htop
    have hdiv_lt : t / hPan49 < (N : ℝ) := (div_lt_iff₀ hPan49_pos).2 ht_lt
    set m : ℕ := Nat.floor (t / hPan49)
    have hm_le : (m : ℝ) ≤ t / hPan49 := Nat.floor_le hdiv0
    have hm_lt_succ : t / hPan49 < (m : ℝ) + 1 := Nat.lt_floor_add_one (t / hPan49)
    have hmN : m < N := by
      have : (m : ℝ) < (N : ℝ) := lt_of_le_of_lt hm_le hdiv_lt
      exact_mod_cast this
    set x : ℝ := t - (m : ℝ) * hPan49
    have hx_mem : x ∈ Icc 0 hPan49 := by
      have h1 : (m : ℝ) * hPan49 ≤ t := (le_div_iff₀ hPan49_pos).1 hm_le
      have h2 : t < ((m : ℝ) + 1) * hPan49 := (div_lt_iff₀ hPan49_pos).1 hm_lt_succ
      exact ⟨by linarith, by linarith⟩
    have ht_eq : t = (m : ℝ) * hPan49 + x := by dsimp [x]; ring
    rw [ht_eq]
    by_cases hmM : m < M
    · exact hpan_active m hmM x hx_mem
    · exact hpan_tail m (not_lt.mp hmM) hmN x hx_mem

def bandDerivH49_LHH_hi_c : List ℤ := [
  -5236332075057462428827648, 27120968882238143118442496, -71914273794402468239507456, 130909890601924379910602752, -185460011061918835958349824, 217659106892142442557997056,
  -215550820548659486188896256, 176589484828675180381339648, -108395650935588405121122304, 26658892044076252248670208, 49130700974802662833782784, -100848391221408514755788800,
  116333208654234709250801664, -92199088661424639502712832, 34219149224973611376312320, 44636573375648094272618496, -127792843613815543898832896, 199198582226248977721851904,
  -246872875103645823668322304, 265034564829361174111846400, -254467188163001903950594048, 221288112851217061530042368, -174686787553090969421217792, 124375722400749065271771136,
  -78441571030542552164990976, 42047592303333768760918016, -17122500586511013481807872, 2880545561997203445121024, 3167482565746484882440192, -4100718459932815812198400,
  2687552473906106771439616, -868568870753978439172096, -362064351126404856807424, 779228805894297383600128, -609064620125219698245632, 216300439987928099192832,
  109734106031054944993280, -241739424740507339718656, 197612505631183968665600, -70482059203884181618688, -44462143881916155166720, 94724990613442172813312,
  -78783689449963157192704, 28004888785162843717632, 20110156240723346718720, -42147913742686607114240, 35421667222208580157440, -12488896721108955299840,
  -9911919586357440151552, 20464925400373982658560, -17264979829750992207872, 5965941841210101465088, 5273515913057063141376, -10634573014963394183168,
  8939790158600570142720, -2977682824326451036160, -2996981294362378895360, 5841101341480988966912, -4857138302768698621952, 1528787778464246661120,
  1799681076701073244160, -3359925336539773534208, 2745157154801677500416, -797421814046143807488, -1130720132174167670784, 2009435871787679219712,
  -1603328998299557429248, 417255311544921620480, 737169667387755069440, -1242175456579738927104, 962596748253567385600, -215508478027462868992,
  -495378103934056923136, 789897235287926374400, -591445081740258836480, 107084894506263248896, 341332947101867311104, -514650973737960079360,
  370500528934848823296, -48594146397326934016, -240161127169441923072, 342432353889491615744, -235842391249547952128, 17274002300054011904,
  171993558154794237952, -232038089824273432576, 152093065209423331328, -901587326331781120, -125059372645496127488, 159760888183593631744,
  -99093316424874065920, -7211685756434120704, 92145429466725744640, -111555993188391976960, 65054871235151790080, 10780112890686865408,
  -68700275496292712448, 78883491112982413312, -42923754707121864704, -11888041028717903872, 51778322826449125376, -56428390641876074496,
  28391012835608494080, 11712269408377241600, -39431108523448074240, 40813123295860752384, -18775294999393206272, -10918037400949096448,
  30345366864610197504, -29850905690199031808, 12379839196704014336, 9879978098672271360, -23621854302289526784, 22102173226606002176,
  -8114296266382376960, -8807278944555368448, 18637033890396504064, -16605259145989324800, 5267685237873180672, 7815674633469820928,
  -14954721401175539712, 12709541377633943552, -3369504330221617152, -6969460797919461376, 12268775235817308160, -9970187369111879680,
  2103092463756378112, 6306561715660128256, -10365466613955690496, 8080625236757708800, -1250490978897231872, -5854035178145447936,
  9098710986898014208, -6828531586519007232, 656414070336913408, 5638372964563943424, -8373938083933978624, 6066677793494663168,
  -203807000037949440, -5693271837836836864, 4069026852017012736 ]
def bandDerivH49_LHH_hi_eps : ℕ := 87624110276474154966

def bandDerivL49_LHH_hi_c : List ℤ := [
  93735159349831379971997696, -176175816568509395896369152, 143610415462994048142278656, -94689530219578992504078336, 39636293719183901985865728, 6119141241361212867870720,
  -25642009514382781455532032, 7085772841572397073039360, 50005886222006309250662400, -132469164553283652324163584, 217280884658070186149019648, -279985880700059914740957184,
  303860621110863489025441792, -285503773215847098596982784, 234544823661722667623383040, -168244473383650830801960960, 104103029308181495930683392, -54011380055664472679776256,
  22052510402690994615091200, -5891026774328817659936768, 72966653886341417271296, 796073135979510884204544, -280047540590180900536320, -93083648779372348833792,
  107320163339670906732544, -919000764100854677504, -45503323140411371814912, 20561571085651355369472, 13034646818254246379520, -17830233066763261575168,
  2746062618718246010880, 8460463078972642557952, -6556316932290667085824, -1034007094873221496832, 4542032868667989950464, -2165090455418761641984,
  -1454831156793782042624, 2264495783247546941440, -505963303366241026048, -1132817154403878305792, 1052164880586707566592, 69469266008839553024,
  -744304735319232610304, 435670762474027614208, 221465347764342751232, -443108111977619128320, 137556002497730969600, 218345783828936654848,
  -240873985334910648320, 4915399970724511744, 168645893460542357504, -115932996999002980352, -44589810740006748160, 114358656464408543232,
  -44136659035642396672, -54653303724561137664, 69664492987070021632, -6347196605258530816, -47994868788029816832, 37423274751382519808,
  10919321263310635008, -36002717329002594304, 16269771807320440832, 16580401846670065664, -23996419815365410816, 3631173932830162944,
  16258078956425576448, -14108250737318297600, -3052172157615341568, 13326168898165276672, -6861260154290044928, -5896772333976158208,
  9680676961709457408, -2028474089957490688, -6484938903680712704, 6277303971090530304, 906513969500389376, -5908194936938823680,
  3495242006072918016, 2509858057467461632, -4853744594203967488, 1378835074979463168, 3278762649193545728, -3694888870723190784,
  -203483318417620992, 3587289808130539520, -2570937599132696576, -1453686815826378752, 1832256853329838080 ]
def bandDerivL49_LHH_hi_eps : ℕ := 22381714862846088935

def bandDerivL49_LLL_hi_c : List ℤ := [
  87083849675098082039037952, -165068877863126504734457856, 138709050913812544653099008, -98466105295773135284469760, 51257167558888916823048192, -7778468219628993902542848,
  -19273153527094293406154752, 18997589773281101254492160, 13285809889512431651127296, -73127010257911407905341440, 147254367415855985171890176, -217380955105138714727153664,
  266109037567778698085531648, -282516131950816395079450624, 265174317922806609026744320, -221580645664140632239636480, 164587011039297607269613568, -107598109195602746624966656,
  60545042919178818117697536, -27962587218362479341993984, 9370149451043580443361280, -1185969695213578203693056, -999055281084372103462912, 751030139352770680979456,
  -125416236603895527243776, -153905681346105071108096, 116860153976247424122880, 326316150622114545664, -51767261132809568256000, 30519549212863676547072,
  7484996814606520287232, -21475653692193438171136, 10547194391317769617408, 4936957665443003236352, -9779786387444262240256, 4197234481869965230080,
  2869754571963943092224, -4765427612077812350976, 1800663155483365867520, 1672775460651985272832, -2453569893476973150208, 802777681664900333568,
  1001853470073174360064, -1321988043814285082624, 361202031099578941440, 618312706977767096320, -739397201005585104896, 158306000853541060608,
  392276085564487237632, -426346582847451561984, 63308637998325694464, 254922574574146027520, -251945122048478543872, 18892779184768155648,
  169100245101459800064, -151785138413899874304, -1255150969021267968, 114144589899896979456, -92777693563022475264, -9642850433114308608,
  78195590555794145280, -57271108221576151040, -12366544647277772800, 54241726281419849728, -35533465999858728960, -12444715517376200704,
  38024496634392477696, -22042107402449321984, -11380202512943415296, 26894120231479803904, -13582682538563862528, -9915512313027231744,
  19165768336894066688, -8242243786659332096, -8407527554277179392, 13747316189867016192, -4859846179363487744, -7017086090389487616,
  9918528436630978560, -2718623120507273216, -5806334917021270016, 7197015043651665920, -1369008808281505792, -4789135993875726336,
  5255137188122722304, -524996942334263296, -3957261301780054016, 3867489931173560320, -2036587592417280, -3293861039786950656,
  2877081699760472064, 320890699039899648, -2780316447358844928, 2173175781587419136, 524859146898505728, -2399584308286193664,
  1676486998765862912, 666044089241698304, -2137776274586730496, 1329087937668710400, 785535662873903104, -1984765479096418304,
  1087242314960601088, 916121579413307392, -967219771701460992 ]
def bandDerivL49_LLL_hi_eps : ℕ := 13934885792242987550

theorem cert_bandDerivH49_LHH_hi :
    checkPanelEpsLoopW 1024 4 26 bandDerivH49_loc_tube.1 bandDerivH49_loc_tube.2
      bandDerivH49_LHH_hi_c bandDerivH49_LHH_hi_eps 26 = true := by
  decide +kernel

theorem cert_bandDerivL49_LHH_hi :
    checkPanelEpsLoopW 800 8 26 bandDerivL49_loc_tube.1 bandDerivL49_loc_tube.2
      bandDerivL49_LHH_hi_c bandDerivL49_LHH_hi_eps 26 = true := by
  decide +kernel

theorem cert_bandDerivL49_LLL_hi :
    checkPanelEpsLoopW 800 8 30 bandDerivL49_loc_tube.1 bandDerivL49_loc_tube.2
      bandDerivL49_LLL_hi_c bandDerivL49_LLL_hi_eps 30 = true := by
  decide +kernel

private lemma mul4_hPan49_hi : ((4 : ℕ) : ℝ) * hPan49 = cH49 := by unfold hPan49 cH49; norm_num
private lemma mul8_hPan49_hi : ((8 : ℕ) : ℝ) * hPan49 = cL49 := by unfold hPan49 cL49; norm_num
private lemma mul26_hPan49_hi : ((26 : ℕ) : ℝ) * hPan49 = LHH49 := by unfold hPan49 LHH49; norm_num
private lemma mul30_hPan49_hi : ((30 : ℕ) : ℝ) * hPan49 = LLL49 := by unfold hPan49 LLL49; norm_num

theorem global_bandDerivH49_LHH_hi :
    InChebTube 88 LHH49 bandDerivH49_LHH_hi_c bandDerivH49_LHH_hi_eps probeH49.bandDeriv := by
  rw [← mul26_hPan49_hi]
  exact inChebTube_of_uniformPanelsW (by decide) (by decide)
    (continuous_probe_bandDeriv probeH49) (by rw [mul4_hPan49_hi]; exact inChebTube_bandDerivH49_loc)
    (fun l hl => by rw [mul4_hPan49_hi] at hl; exact SmoothTruncProbe.bandDeriv_eq_zero_of_ge probeH49 hl)
    cert_bandDerivH49_LHH_hi

theorem global_bandDerivL49_LHH_hi :
    InChebTube 88 LHH49 bandDerivL49_LHH_hi_c bandDerivL49_LHH_hi_eps probeL49.bandDeriv := by
  rw [← mul26_hPan49_hi]
  exact inChebTube_of_uniformPanelsW (by decide) (by decide)
    (continuous_probe_bandDeriv probeL49) (by rw [mul8_hPan49_hi]; exact inChebTube_bandDerivL49_loc)
    (fun l hl => by rw [mul8_hPan49_hi] at hl; exact SmoothTruncProbe.bandDeriv_eq_zero_of_ge probeL49 hl)
    cert_bandDerivL49_LHH_hi

theorem global_bandDerivL49_LLL_hi :
    InChebTube 88 LLL49 bandDerivL49_LLL_hi_c bandDerivL49_LLL_hi_eps probeL49.bandDeriv := by
  rw [← mul30_hPan49_hi]
  exact inChebTube_of_uniformPanelsW (by decide) (by decide)
    (continuous_probe_bandDeriv probeL49) (by rw [mul8_hPan49_hi]; exact inChebTube_bandDerivL49_loc)
    (fun l hl => by rw [mul8_hPan49_hi] at hl; exact SmoothTruncProbe.bandDeriv_eq_zero_of_ge probeL49 hl)
    cert_bandDerivL49_LLL_hi

end TruthMines.UnconditionalPrimeGaps
