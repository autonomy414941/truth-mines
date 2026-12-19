import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHA_D1_3

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHA_btenc4_p0 : List (List Int) := [
  [
    Int.negSucc 81580770931, Int.ofNat 23189753, Int.ofNat 166998744352, Int.ofNat 55003677521, Int.negSucc 146703337460, Int.negSucc 78682453878, Int.ofNat 160319395836, Int.ofNat 174691058370,
    Int.negSucc 64704971392, Int.negSucc 170195149380, Int.ofNat 30346152885, Int.ofNat 228142148610, Int.ofNat 100602130196, Int.negSucc 159786510160, Int.negSucc 203712273907, Int.ofNat 33617407228,
    Int.ofNat 241328971487, Int.negSucc 77745177409, Int.negSucc 104329446685, Int.negSucc 111704403463, Int.negSucc 175680462848, Int.ofNat 913596349383, Int.negSucc 790712887470, Int.ofNat 471402192150,
    Int.negSucc 633140688194, Int.ofNat 425002727055, Int.negSucc 194862414209, Int.ofNat 552805886718, Int.negSucc 562286678343, Int.negSucc 113577032773, Int.ofNat 534642066229, Int.negSucc 526196925344,
    Int.ofNat 730495703893, Int.negSucc 1108373703433, Int.ofNat 1046318538530, Int.negSucc 434523281415, Int.negSucc 239184733893, Int.ofNat 562290773594, Int.negSucc 527172132259, Int.ofNat 341257069957,
    Int.negSucc 171161811929, Int.ofNat 69793421554, Int.negSucc 23744177165, Int.ofNat 6847802765, Int.negSucc 1691931667, Int.ofNat 360767876, Int.negSucc 66726967, Int.ofNat 10738736,
    Int.negSucc 1503448, Int.ofNat 181316, Int.negSucc 18004, Int.ofNat 1172, Int.ofNat 55, Int.negSucc 41, Int.ofNat 10, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 141442265582, Int.ofNat 56851448, Int.negSucc 289521532148, Int.negSucc 95388998247, Int.ofNat 254356045611, Int.ofNat 136518853547, Int.negSucc 277783285268, Int.negSucc 302766604280,
    Int.ofNat 112148577048, Int.ofNat 295049790622, Int.negSucc 52455294437, Int.negSucc 395303544737, Int.negSucc 174366623475, Int.ofNat 276777958997, Int.ofNat 353128324506, Int.negSucc 58670011401,
    Int.negSucc 417223617405, Int.ofNat 132736947660, Int.ofNat 183366784081, Int.ofNat 190940915278, Int.ofNat 306129329476, Int.negSucc 1582615127170, Int.ofNat 1368368467693, Int.negSucc 815603126199,
    Int.ofNat 1097219301923, Int.negSucc 737589458467, Int.ofNat 338128492796, Int.negSucc 956266663408, Int.ofNat 971544037307, Int.ofNat 198817805905, Int.negSucc 927134612060, Int.ofNat 911816687725,
    Int.negSucc 1265578419387, Int.ofNat 1920134323752, Int.negSucc 1812419996011, Int.ofNat 752329411617, Int.ofNat 414859114021, Int.negSucc 974501622748, Int.ofNat 913501131132, Int.negSucc 591296359611,
    Int.ofNat 296555958796, Int.negSucc 120918812535, Int.ofNat 41135526255, Int.negSucc 11862910822, Int.ofNat 2930902242, Int.negSucc 624916630, Int.ofNat 115575831, Int.negSucc 18598740,
    Int.ofNat 2603584, Int.negSucc 313938, Int.ofNat 31161, Int.negSucc 2026, Int.negSucc 96, Int.ofNat 72, Int.negSucc 18, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 85612124169, Int.negSucc 314215168, Int.ofNat 175195058445, Int.ofNat 57809633939, Int.negSucc 153974007043, Int.negSucc 82925049684, Int.ofNat 167634670604, Int.ofNat 182947511546,
    Int.negSucc 67780147070, Int.negSucc 178502117370, Int.ofNat 31294021530, Int.ofNat 238568566376, Int.ofNat 105383512857, Int.negSucc 166791210281, Int.negSucc 213561853026, Int.ofNat 36623085697,
    Int.ofNat 249115233507, Int.negSucc 74409974466, Int.negSucc 118157573757, Int.negSucc 107693475882, Int.negSucc 189740757967, Int.ofNat 954024646102, Int.negSucc 820895057746, Int.ofNat 488760049748,
    Int.negSucc 662677584832, Int.ofNat 448563968626, Int.negSucc 205479190923, Int.ofNat 572540935127, Int.negSucc 578436897016, Int.negSucc 125829569172, Int.ofNat 561718940629, Int.negSucc 550496311815,
    Int.ofNat 763334993110, Int.negSucc 1157797628702, Int.ofNat 1092239016842, Int.negSucc 452383416445, Int.negSucc 251589905632, Int.ofNat 588744247588, Int.negSucc 551496101551, Int.ofNat 356845430379,
    Int.negSucc 178923664331, Int.ofNat 72938582745, Int.negSucc 24807747316, Int.ofNat 7152636169, Int.negSucc 1766741944, Int.ofNat 376597484, Int.negSucc 69628220, Int.ofNat 11200371,
    Int.negSucc 1567087, Int.ofNat 188801, Int.negSucc 18706, Int.ofNat 1207, Int.ofNat 61, Int.negSucc 44, Int.ofNat 11, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 18850235468, Int.ofNat 598521629, Int.negSucc 38484637384, Int.negSucc 12865171036, Int.ofNat 33933785563, Int.ofNat 18812998228, Int.negSucc 35956737327, Int.negSucc 39690138861,
    Int.ofNat 14731620116, Int.ofNat 39138975372, Int.negSucc 6025360238, Int.negSucc 51197835802, Int.negSucc 22904952487, Int.ofNat 35325918374, Int.ofNat 46679213781, Int.negSucc 10168730951,
    Int.negSucc 48363738561, Int.ofNat 5137454449, Int.ofNat 39606353720, Int.ofNat 8771270326, Int.ofNat 50211745821, Int.negSucc 202661745472, Int.ofNat 166806489868, Int.negSucc 98308888718,
    Int.ofNat 143163401536, Int.negSucc 102780210469, Int.ofNat 46799717504, Int.negSucc 114183391869, Int.ofNat 109123265700, Int.ofNat 38111668451, Int.negSucc 124708134314, Int.ofNat 118540018010,
    Int.negSucc 162963513174, Int.ofNat 246538573847, Int.negSucc 231417210070, Int.ofNat 93940997955, Int.ofNat 56311844525, Int.negSucc 127537491587, Int.ofNat 118718557344, Int.negSucc 76569283105,
    Int.ofNat 38302949230, Int.negSucc 15583062174, Int.ofNat 5289957849, Int.negSucc 1522224713, Int.ofNat 375200027, Int.negSucc 79785129, Int.ofNat 14709438, Int.negSucc 2357835,
    Int.ofNat 328330, Int.negSucc 39258, Int.ofNat 3825, Int.negSucc 230, Int.negSucc 17, Int.ofNat 10, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 33442644422, Int.negSucc 778362953, Int.negSucc 68593936513, Int.negSucc 22351214461, Int.ofNat 60095945515, Int.ofNat 31448894730, Int.negSucc 67112917375, Int.negSucc 72477654877,
    Int.ofNat 26806279069, Int.ofNat 70011158139, Int.negSucc 13700743047, Int.negSucc 95466271307, Int.negSucc 41676736543, Int.ofNat 67542171105, Int.ofNat 84014305967, Int.negSucc 10718424592,
    Int.negSucc 108378215230, Int.ofNat 48250038033, Int.ofNat 22973702778, Int.ofNat 67563891883, Int.ofNat 59722267901, Int.negSucc 385295784868, Int.ofNat 344455661277, Int.negSucc 206807793678,
    Int.ofNat 263552357318, Int.negSucc 168368275545, Int.ofNat 77594987951, Int.negSucc 243912997417, Int.ofNat 257073159387, Int.ofNat 31399719917, Int.negSucc 217674272976, Int.ofNat 219594875555,
    Int.negSucc 306900758066, Int.ofNat 466591194478, Int.negSucc 442156057159, Int.ofNat 186387451899, Int.ofNat 96717875844, Int.negSucc 233560281070, Int.ofNat 220063521732, Int.negSucc 142814477358,
    Int.ofNat 71759910526, Int.negSucc 29306323334, Int.ofNat 9984895756, Int.negSucc 2883973345, Int.ofNat 713719548, Int.negSucc 152463925, Int.ofNat 28260080, Int.negSucc 4560100,
    Int.ofNat 640687, Int.negSucc 77699, Int.ofNat 7808, Int.negSucc 532, Int.negSucc 16, Int.ofNat 16, Int.negSucc 4, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 55514901396, Int.ofNat 786045203, Int.ofNat 113784733261, Int.ofNat 37235328707, Int.negSucc 99792740741, Int.negSucc 52734889735, Int.ofNat 110504113382, Int.ofNat 119754217767,
    Int.negSucc 44316869022, Int.negSucc 116066339202, Int.ofNat 21920721404, Int.ofNat 157212564264, Int.ofNat 68900796079, Int.negSucc 110792220183, Int.negSucc 139143315939, Int.ofNat 19800673872,
    Int.ofNat 173732555828, Int.negSucc 69386465780, Int.negSucc 51075852386, Int.negSucc 97942109200, Int.negSucc 107158448074, Int.ofNat 632557287348, Int.negSucc 558539000175, Int.ofNat 334449623490,
    Int.negSucc 434890988241, Int.ofNat 283306875610, Int.negSucc 130271516064, Int.ofNat 393581356519, Int.negSucc 409386894625, Int.negSucc 62028935773, Int.ofNat 362322482226, Int.negSucc 361988509415,
    Int.ofNat 504596969050, Int.negSucc 766572438902, Int.ofNat 725359690630, Int.negSucc 304019229583, Int.negSucc 161427117150, Int.ofNat 385727362221, Int.negSucc 362734763334, Int.ofNat 235173215586,
    Int.negSucc 118084538393, Int.ofNat 48196103048, Int.negSucc 16411423358, Int.ofNat 4737408362, Int.negSucc 1171667605, Int.ofNat 250113275, Int.negSucc 46321517, Int.ofNat 7466903,
    Int.negSucc 1047661, Int.ofNat 126783, Int.negSucc 12682, Int.ofNat 850, Int.ofNat 31, Int.negSucc 27, Int.ofNat 7, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 47073392930, Int.negSucc 643737800, Int.negSucc 96487948935, Int.negSucc 31582499772, Int.ofNat 84625738892, Int.ofNat 44739194572, Int.negSucc 93674837947, Int.negSucc 101531494253,
    Int.ofNat 37574104242, Int.ofNat 98418488742, Int.negSucc 18558551711, Int.negSucc 133269055748, Int.negSucc 58415890682, Int.ofNat 93901810434, Int.ofNat 117984753381, Int.negSucc 16873179146,
    Int.negSucc 147082744502, Int.ofNat 58429740626, Int.ofNat 43796938150, Int.ofNat 82535003867, Int.ofNat 91144387314, Int.negSucc 536120638372, Int.ofNat 473135177999, Int.negSucc 283279460217,
    Int.ofNat 368679386231, Int.negSucc 240357294321, Int.ofNat 110481376688, Int.negSucc 333298730258, Int.ofNat 346499492411, Int.ofNat 52964674254, Int.negSucc 307272428062, Int.ofNat 306852866716,
    Int.negSucc 427694838782, Int.ofNat 649736104419, Int.negSucc 614771794004, Int.ofNat 257605535591, Int.ofNat 136918580735, Int.negSucc 327017041374, Int.ofNat 307498670693, Int.negSucc 199353446224,
    Int.ofNat 100095801074, Int.negSucc 40852956197, Int.ofNat 13910637157, Int.negSucc 4015415557, Int.ofNat 993075023, Int.negSucc 211982858, Int.ofNat 39258229, Int.negSucc 6328032,
    Int.ofNat 887815, Int.negSucc 107429, Int.ofNat 10744, Int.negSucc 719, Int.negSucc 26, Int.ofNat 23, Int.negSucc 6, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 20691599464, Int.ofNat 437597681, Int.ofNat 42451902139, Int.ofNat 13847271373, Int.negSucc 37197637196, Int.negSucc 19502408710, Int.ofNat 41475837205, Int.ofNat 44819806581,
    Int.negSucc 16578605403, Int.negSucc 43320331598, Int.ofNat 8422379867, Int.ofNat 58996110241, Int.ofNat 25771150175, Int.negSucc 41707945964, Int.negSucc 51982513297, Int.ofNat 6793175285,
    Int.ofNat 66611223941, Int.negSucc 29077707532, Int.negSucc 15144108795, Int.negSucc 40827778016, Int.negSucc 37479100445, Int.ofNat 237912741101, Int.negSucc 212225862132, Int.ofNat 127363433854,
    Int.negSucc 162911685824, Int.ofNat 104416133296, Int.negSucc 48035272823, Int.ofNat 150079671333, Int.negSucc 157845437142, Int.negSucc 20126828314, Int.ofNat 134764645751, Int.negSucc 135692745190,
    Int.ofNat 189555207029, Int.negSucc 288173376269, Int.ofNat 273021205730, Int.negSucc 114971727596, Int.negSucc 59913971308, Int.ofNat 144401948760, Int.negSucc 136009436920, Int.ofNat 88250252900,
    Int.negSucc 44337394101, Int.ofNat 18105139726, Int.negSucc 6167914711, Int.ofNat 1781308158, Int.negSucc 440782591, Int.ofNat 94146944, Int.negSucc 17447957, Int.ofNat 2814893,
    Int.negSucc 395387, Int.ofNat 47931, Int.negSucc 4812, Int.ofNat 327, Int.ofNat 10, Int.negSucc 10, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc4_p1 : List (List Int) := [
  [
    Int.negSucc 6605348140, Int.negSucc 262120541, Int.ofNat 13459181117, Int.ofNat 4515484261, Int.negSucc 11882680256, Int.negSucc 6648900662, Int.ofNat 12477672295, Int.ofNat 13827078294,
    Int.negSucc 5134733503, Int.negSucc 13684073949, Int.ofNat 2010228559, Int.ofNat 17774141247, Int.ofNat 7989186312, Int.negSucc 12210339838, Int.negSucc 16295730084, Int.ofNat 3778868941,
    Int.ofNat 16230370330, Int.negSucc 557262599, Int.negSucc 15390324525, Int.negSucc 1366257045, Int.negSucc 18584179786, Int.ofNat 70169499655, Int.negSucc 56842311437, Int.ofNat 33364726673,
    Int.negSucc 49824810362, Int.ofNat 36492695753, Int.negSucc 16653071290, Int.ofNat 38714784913, Int.negSucc 36175382674, Int.negSucc 14526726880, Int.ofNat 43800255212, Int.negSucc 41232582302,
    Int.ofNat 56519314054, Int.negSucc 85407725479, Int.ofNat 80020640206, Int.negSucc 32254833577, Int.negSucc 19825966185, Int.ofNat 44425972709, Int.negSucc 41266356078, Int.ofNat 26586161350,
    Int.negSucc 13288896238, Int.ofNat 5402727907, Int.negSucc 1832860281, Int.ofNat 527066815, Int.negSucc 129818239, Int.ofNat 27582853, Int.negSucc 5080344, Int.ofNat 813369,
    Int.negSucc 113077, Int.ofNat 13484, Int.negSucc 1306, Int.ofNat 76, Int.ofNat 6, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 22205165138, Int.ofNat 171139707, Int.negSucc 45417697451, Int.negSucc 15014752312, Int.ofNat 39937155374, Int.ofNat 21603194419, Int.negSucc 43307697947, Int.negSucc 47343841006,
    Int.ofNat 17543796257, Int.ofNat 46265794071, Int.negSucc 7964410018, Int.negSucc 61641517171, Int.negSucc 27282589055, Int.ofNat 43014576689, Int.ofNat 55321789931, Int.negSucc 9848387598,
    Int.negSucc 63506365896, Int.ofNat 17371831928, Int.ofNat 32986402977, Int.ofNat 25336201795, Int.ofNat 50698875096, Int.negSucc 246169238166, Int.ofNat 210481195902, Int.negSucc 125130408007,
    Int.ofNat 171382110186, Int.negSucc 117052257361, Int.ofNat 53610787473, Int.negSucc 146476236954, Int.ofNat 146874657299, Int.ofNat 34439443347, Int.negSucc 145865111379, Int.ofNat 142316509866,
    Int.negSucc 197101142237, Int.ofNat 298840588924, Int.negSucc 281713717718, Int.ofNat 116348446786, Int.ofNat 65410832672, Int.negSucc 152332421014, Int.ofNat 142564277796, Int.negSucc 92203001713,
    Int.ofNat 46215358421, Int.negSucc 18834327278, Int.ofNat 6404130363, Int.negSucc 1845934085, Int.ofNat 455817082, Int.negSucc 97128171, Int.ofNat 17950518, Int.negSucc 2886067,
    Int.ofNat 403529, Int.negSucc 48564, Int.ofNat 4800, Int.negSucc 307, Int.negSucc 16, Int.ofNat 11, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 22563503499, Int.negSucc 161638686, Int.ofNat 46164895117, Int.ofNat 15258330263, Int.negSucc 40589140071, Int.negSucc 21938092107, Int.ofNat 44049318345, Int.ofNat 48139305201,
    Int.negSucc 17837026247, Int.negSucc 47027820967, Int.ofNat 8124465753, Int.ofNat 62694802260, Int.ofNat 27737708660, Int.negSucc 43765113208, Int.negSucc 56241527271, Int.ofNat 9944364998,
    Int.ofNat 64755050920, Int.negSucc 18031804829, Int.negSucc 33058752043, Int.negSucc 26278195548, Int.negSucc 51206857524, Int.ofNat 250414987183, Int.negSucc 214381773357, Int.ofNat 127484125350,
    Int.negSucc 174258366340, Int.ofNat 118787805697, Int.negSucc 54379276064, Int.ofNat 149235000622, Int.negSucc 149886109809, Int.negSucc 34637801427, Int.ofNat 148194474019, Int.negSucc 144707250250,
    Int.ofNat 200468391728, Int.negSucc 303988933340, Int.ofNat 286617563633, Int.negSucc 118443912555, Int.negSucc 66442863036, Int.ofNat 154887413260, Int.negSucc 144982540619, Int.ofNat 93775936767,
    Int.negSucc 47006960580, Int.ofNat 19158038010, Int.negSucc 6514555208, Int.ofNat 1877867041, Int.negSucc 463729837, Int.ofNat 98820861, Int.negSucc 18264779, Int.ofNat 2936878,
    Int.negSucc 410687, Int.ofNat 49436, Int.negSucc 4889, Int.ofNat 313, Int.ofNat 16, Int.negSucc 11, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12225982232, Int.ofNat 191791324, Int.negSucc 25008154134, Int.negSucc 8298864081, Int.ofNat 22007343667, Int.ofNat 11995604049, Int.negSucc 23700694018, Int.negSucc 25985812084,
    Int.ofNat 9632337954, Int.ofNat 25461528783, Int.negSucc 4243202122, Int.negSucc 33737472863, Int.negSucc 14979962742, Int.ofNat 23463284578, Int.ofNat 30424783748, Int.negSucc 5783896866,
    Int.negSucc 33892640653, Int.ofNat 7686135985, Int.ofNat 20433751311, Int.ofNat 11490803485, Int.ofNat 29293976614, Int.negSucc 134340329510, Int.ofNat 113601922359, Int.negSucc 67360294884,
    Int.ofNat 93924352923, Int.negSucc 65095320620, Int.ofNat 29719799302, Int.negSucc 78658441590, Int.ofNat 77855203409, Int.ofNat 20696674170, Int.negSucc 80499744994, Int.ofNat 77916469497,
    Int.negSucc 107689633245, Int.ofNat 163203943416, Int.negSucc 153672305831, Int.ofNat 63154179668, Int.ofNat 36179947068, Int.negSucc 83563730234, Int.ofNat 78081972818, Int.negSucc 50458453744,
    Int.ofNat 25276769380, Int.negSucc 10295951731, Int.ofNat 3499184116, Int.negSucc 1008108196, Int.ofNat 248798446, Int.negSucc 52983080, Int.ofNat 9784894, Int.negSucc 1571803,
    Int.ofNat 219505, Int.negSucc 26367, Int.ofNat 2595, Int.negSucc 163, Int.negSucc 9, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 834733002, Int.negSucc 214595279, Int.negSucc 1727365339, Int.negSucc 500827540, Int.ofNat 1475824321, Int.ofNat 581464280, Int.negSucc 1994609250, Int.negSucc 1998382907,
    Int.ofNat 731892393, Int.ofNat 1789011325, Int.negSucc 643189867, Int.negSucc 2828250938, Int.negSucc 1135350337, Int.ofNat 2162366675, Int.ofNat 2195554112, Int.ofNat 476640279,
    Int.negSucc 4962664657, Int.ofNat 5140979101, Int.negSucc 4188703102, Int.ofNat 6886480765, Int.negSucc 1441746587, Int.negSucc 12167088282, Int.ofNat 13445174539, Int.negSucc 8412312689,
    Int.ofNat 7523685457, Int.negSucc 2816795634, Int.ofNat 1440922080, Int.negSucc 10248672262, Int.ofNat 12771720802, Int.negSucc 2860894694, Int.negSucc 5056802705, Int.ofNat 6413447874,
    Int.negSucc 9428194210, Int.ofNat 14514490115, Int.negSucc 14132094846, Int.ofNat 6595315598, Int.ofNat 2079985547, Int.negSucc 6520719716, Int.ofNat 6400790136, Int.negSucc 4238327287,
    Int.ofNat 2160018438, Int.negSucc 892774421, Int.ofNat 307626549, Int.negSucc 89871690, Int.ofNat 22513036, Int.negSucc 4874596, Int.ofNat 917743, Int.negSucc 150906,
    Int.ofNat 21729, Int.negSucc 2735, Int.ofNat 296, Int.negSucc 25, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10128308146, Int.ofNat 203966787, Int.ofNat 20751461535, Int.ofNat 6770996071, Int.negSucc 18190374523, Int.negSucc 9558714758, Int.ofNat 20237996222, Int.ofNat 21887803994,
    Int.negSucc 8099079981, Int.negSucc 21175737442, Int.ofNat 4080645295, Int.ofNat 28790348731, Int.ofNat 12590505349, Int.negSucc 20334995513, Int.negSucc 25396807904, Int.ofNat 3400606612,
    Int.ofNat 32310880253, Int.negSucc 13744503502, Int.negSucc 8003727478, Int.negSucc 19277178332, Int.negSucc 18761456237, Int.ofNat 116081472213, Int.negSucc 103209779642, Int.ofNat 61902217736,
    Int.negSucc 79588859712, Int.ofNat 51321569869, Int.negSucc 23670926653, Int.ofNat 72956894832, Int.negSucc 76418363763, Int.negSucc 10313584671, Int.ofNat 65987797935, Int.negSucc 66296753453,
    Int.ofNat 92532652690, Int.negSucc 140598655407, Int.ofNat 133133037071, Int.negSucc 55972878127, Int.negSucc 29350095266, Int.ofNat 70534298485, Int.negSucc 66399593647, Int.ofNat 43072124735,
    Int.negSucc 21635596034, Int.ofNat 8833485292, Int.negSucc 3008878446, Int.ofNat 868842693, Int.negSucc 214960343, Int.ofNat 45905444, Int.negSucc 8505779, Int.ofNat 1371901,
    Int.negSucc 192636, Int.ofNat 23340, Int.negSucc 2340, Int.ofNat 158, Int.ofNat 5, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 13195082921, Int.negSucc 161245961, Int.negSucc 27027004280, Int.negSucc 8851847721, Int.ofNat 23711394025, Int.ofNat 12561894446, Int.negSucc 26195251682, Int.negSucc 28414073975,
    Int.ofNat 10517977361, Int.ofNat 27565458316, Int.negSucc 5155196722, Int.negSucc 37269637273, Int.negSucc 16351729834, Int.ofNat 26237386202, Int.ofNat 33034527640, Int.negSucc 4829588535,
    Int.negSucc 40884762369, Int.ofNat 15797943097, Int.ofNat 12976740261, Int.ofNat 22331484592, Int.ofNat 26009999810, Int.negSucc 149864438025, Int.ofNat 131867726409, Int.negSucc 78908160915,
    Int.ofNat 103183162865, Int.negSucc 67602193842, Int.ofNat 31100819878, Int.negSucc 92818524696, Int.ofNat 96155458746, Int.ofNat 15386893062, Int.negSucc 86170046544, Int.ofNat 85872153801,
    Int.negSucc 119604427747, Int.ofNat 181635288184, Int.negSucc 171787528324, Int.ofNat 71881026776, Int.ofNat 38415917057, Int.negSucc 91521765122, Int.ofNat 86019017225, Int.negSucc 55753565516,
    Int.ofNat 27989309736, Int.negSucc 11421900043, Int.ofNat 3888695871, Int.negSucc 1122351241, Int.ofNat 277534863, Int.negSucc 59233284, Int.ofNat 10967644, Int.negSucc 1767461,
    Int.ofNat 247895, Int.negSucc 29981, Int.ofNat 2995, Int.negSucc 199, Int.negSucc 7, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11255305815, Int.ofNat 104794446, Int.ofNat 23051890330, Int.ofNat 7560342400, Int.negSucc 20230072027, Int.negSucc 10749261324, Int.ofNat 22291640351, Int.ofNat 24205859966,
    Int.negSucc 8961530192, Int.negSucc 23506568127, Int.ofNat 4347310387, Int.ofNat 31716955880, Int.ofNat 13932012438, Int.negSucc 22301180769, Int.negSucc 28162643880, Int.ofNat 4244870859,
    Int.ofNat 34496725991, Int.negSucc 12817572937, Int.negSucc 11864225212, Int.negSucc 18182251107, Int.negSucc 22673324385, Int.ofNat 127407775189, Int.negSucc 111675472714, Int.ofNat 66768135646,
    Int.negSucc 87858441685, Int.ofNat 57894136179, Int.negSucc 26607725572, Int.ofNat 78477124989, Int.negSucc 80959941449, Int.negSucc 13732605731, Int.ofNat 73565664136, Int.negSucc 73093071363,
    Int.ofNat 101726949655, Int.negSucc 154455865453, Int.ofNat 146018233421, Int.negSucc 60990515541, Int.negSucc 32824460895, Int.ofNat 77952897731, Int.negSucc 73222926068, Int.ofNat 47445554452,
    Int.negSucc 23813428485, Int.ofNat 9716013911, Int.negSucc 3307329429, Int.ofNat 954386187, Int.negSucc 235954639, Int.ofNat 50347921, Int.negSucc 9320027, Int.ofNat 1501466,
    Int.negSucc 210498, Int.ofNat 25441, Int.negSucc 2538, Int.ofNat 168, Int.ofNat 6, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc4_p2 : List (List Int) := [
  [
    Int.ofNat 7168371170, Int.negSucc 54397451, Int.negSucc 14680581393, Int.negSucc 4818718389, Int.ofNat 12885847212, Int.ofNat 6858922852, Int.negSucc 14177108512, Int.negSucc 15404410268,
    Int.ofNat 5703565954, Int.ofNat 14968397687, Int.negSucc 2749722578, Int.negSucc 20171905451, Int.negSucc 8866984251, Int.ofNat 14173152998, Int.ofNat 17930335456, Int.negSucc 2751099884,
    Int.negSucc 21826782434, Int.ofNat 7913176448, Int.ofNat 7858448909, Int.ofNat 11250432068, Int.ofNat 14625626151, Int.negSucc 80982313418, Int.ofNat 70817846203, Int.negSucc 42318604847,
    Int.ofNat 55896592699, Int.negSucc 36959684222, Int.ofNat 16976544441, Int.negSucc 49716336057, Int.ofNat 51159168710, Int.ofNat 8977117726, Int.negSucc 46876985678, Int.ofNat 46493094625,
    Int.negSucc 64676426698, Int.ofNat 98188794092, Int.negSucc 92800556397, Int.ofNat 38720747694, Int.ofNat 20926648357, Int.negSucc 49603321002, Int.ofNat 46577118028, Int.negSucc 30174723598,
    Int.ofNat 15143067944, Int.negSucc 6177775813, Int.ofNat 2102692394, Int.negSucc 606702255, Int.ofNat 149978637, Int.negSucc 31998183, Int.ofNat 5922346, Int.negSucc 953914,
    Int.ofNat 133700, Int.negSucc 16152, Int.ofNat 1610, Int.negSucc 106, Int.negSucc 4, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3404100368, Int.ofNat 20879529, Int.ofNat 6970338476, Int.ofNat 2289479530, Int.negSucc 6119317897, Int.negSucc 3262381271, Int.ofNat 6723050821, Int.ofNat 7309383395,
    Int.negSucc 2706543992, Int.negSucc 7106438436, Int.ofNat 1297446914, Int.ofNat 9566294637, Int.ofNat 4207927641, Int.negSucc 6717044724, Int.negSucc 8511032520, Int.ofNat 1325870350,
    Int.ofNat 10303967119, Int.negSucc 3651519132, Int.negSucc 3860633226, Int.negSucc 5199981233, Int.negSucc 7026697563, Int.ofNat 38386479987, Int.negSucc 33496312961, Int.ofNat 20006475497,
    Int.negSucc 26517077744, Int.ofNat 17590091175, Int.negSucc 8078474473, Int.ofNat 23497448278, Int.negSucc 24120886083, Int.negSucc 4362136077, Int.ofNat 22270392245, Int.negSucc 22053002096,
    Int.ofNat 30664758500, Int.negSucc 46547628223, Int.ofNat 43982167993, Int.negSucc 18333473947, Int.negSucc 9946213535, Int.ofNat 23535273299, Int.negSucc 22092311473, Int.ofNat 14310031023,
    Int.negSucc 7180587623, Int.ofNat 2929101340, Int.negSucc 996864713, Int.ofNat 287602988, Int.negSucc 71088795, Int.ofNat 15165096, Int.negSucc 2806420, Int.ofNat 451953,
    Int.negSucc 63330, Int.ofNat 7648, Int.negSucc 761, Int.ofNat 50, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1081935366, Int.negSucc 4554301, Int.negSucc 2213676667, Int.negSucc 727732963, Int.ofNat 1944179236, Int.ofNat 1039230446, Int.negSucc 2130957223, Int.negSucc 2319214876,
    Int.ofNat 858798690, Int.ofNat 2256967927, Int.negSucc 407783652, Int.negSucc 3032753699, Int.negSucc 1335831672, Int.ofNat 2127235217, Int.ofNat 2701579630, Int.negSucc 429675784,
    Int.negSucc 3244876157, Int.ofNat 1107890212, Int.ofNat 1291832293, Int.ofNat 1577639848, Int.ofNat 2278284189, Int.negSucc 12163866554, Int.ofNat 10574639848, Int.negSucc 6309569481,
    Int.ofNat 8411591781, Int.negSucc 5612532692, Int.ofNat 2582210505, Int.negSucc 7414276164, Int.ofNat 7576792852, Int.ofNat 1437489938, Int.negSucc 7082173571, Int.ofNat 6995652997,
    Int.negSucc 9720712120, Int.ofNat 14750957510, Int.negSucc 13931363325, Int.ofNat 5797559989, Int.ofNat 3165052969, Int.negSucc 7468020007, Int.ofNat 7006373320, Int.negSucc 4537040347,
    Int.ofNat 2276175600, Int.negSucc 928338505, Int.ofNat 315891685, Int.negSucc 91122203, Int.ofNat 22519341, Int.negSucc 4803017, Int.ofNat 888631, Int.negSucc 143067,
    Int.ofNat 20039, Int.negSucc 2418, Int.ofNat 240, Int.negSucc 15, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 124589739, Int.negSucc 338473, Int.ofNat 252697768, Int.ofNat 83309418, Int.negSucc 222635012, Int.negSucc 120821763, Int.ofNat 240698590, Int.ofNat 263710800,
    Int.negSucc 97559496, Int.negSucc 258088895, Int.ofNat 43774807, Int.ofNat 343387776, Int.ofNat 152786306, Int.negSucc 239494306, Int.negSucc 307283358, Int.ofNat 52671289,
    Int.ofNat 356748455, Int.negSucc 97196639, Int.negSucc 187323236, Int.negSucc 133361937, Int.negSucc 293737739, Int.ofNat 1377862319, Int.negSucc 1170209401, Int.ofNat 692600827,
    Int.negSucc 955649150, Int.ofNat 661843667, Int.negSucc 312918689, Int.ofNat 824340682, Int.negSucc 816736136, Int.negSucc 197360797, Int.ofNat 816986944, Int.negSucc 796760375,
    Int.ofNat 1103122162, Int.negSucc 1669856941, Int.ofNat 1572127351, Int.negSucc 647978341, Int.negSucc 366280717, Int.ofNat 850677111, Int.negSucc 795629865, Int.ofNat 514389192,
    Int.negSucc 257762565, Int.ofNat 105024009, Int.negSucc 35703657, Int.ofNat 10289329, Int.negSucc 2540275, Int.ofNat 541193, Int.negSucc 99998, Int.ofNat 16073,
    Int.negSucc 2246, Int.ofNat 270, Int.negSucc 26, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 64458919, Int.ofNat 281996, Int.ofNat 134068605, Int.ofNat 44100806, Int.negSucc 117179798, Int.negSucc 61629181, Int.ofNat 130222303, Int.ofNat 140607684,
    Int.negSucc 52254802, Int.negSucc 136026547, Int.ofNat 26152237, Int.ofNat 184423169, Int.ofNat 80049504, Int.negSucc 129980393, Int.negSucc 164395075, Int.ofNat 26228886,
    Int.ofNat 199154871, Int.negSucc 77629829, Int.negSucc 60708118, Int.negSucc 118294650, Int.negSucc 117279293, Int.ofNat 735195101, Int.negSucc 655460676, Int.ofNat 395688949,
    Int.negSucc 510244627, Int.ofNat 325026787, Int.negSucc 139649239, Int.ofNat 450956852, Int.negSucc 477442288, Int.negSucc 70547586, Int.ofNat 422219177, Int.negSucc 421385900,
    Int.ofNat 587019330, Int.negSucc 893768610, Int.ofNat 847226510, Int.negSucc 355793181, Int.negSucc 188225565, Int.ofNat 450805054, Int.negSucc 424202605, Int.ofNat 275134247,
    Int.negSucc 138192014, Int.ofNat 56417609, Int.negSucc 19215408, Int.ofNat 5548001, Int.negSucc 1372418, Int.ofNat 293022, Int.negSucc 54278, Int.ofNat 8751,
    Int.negSucc 1228, Int.ofNat 148, Int.negSucc 14, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 17444169, Int.ofNat 616537, Int.negSucc 36830496, Int.negSucc 12332321, Int.ofNat 32142003, Int.ofNat 17297849, Int.negSucc 34897152, Int.negSucc 37871541,
    Int.ofNat 14235177, Int.ofNat 36973003, Int.negSucc 6464953, Int.negSucc 49059794, Int.negSucc 21226735, Int.ofNat 34119243, Int.ofNat 45094149, Int.negSucc 10679085,
    Int.negSucc 45703645, Int.ofNat 7850237, Int.ofNat 31271250, Int.ofNat 17952551, Int.ofNat 37634836, Int.negSucc 190919701, Int.ofNat 165423722, Int.negSucc 100557779,
    Int.ofNat 137376560, Int.negSucc 90682143, Int.ofNat 34868329, Int.negSucc 106831028, Int.ofNat 110564512, Int.ofNat 29317582, Int.negSucc 115784481, Int.ofNat 111695377,
    Int.negSucc 153696061, Int.ofNat 233715088, Int.negSucc 220801299, Int.ofNat 90995968, Int.ofNat 52057638, Int.negSucc 120500916, Int.ofNat 112708097, Int.negSucc 72888974,
    Int.ofNat 36536066, Int.negSucc 14890492, Int.ofNat 5063273, Int.negSucc 1459411, Int.ofNat 360338, Int.negSucc 76768, Int.ofNat 14183, Int.negSucc 2279,
    Int.ofNat 318, Int.negSucc 38, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 17352227, Int.negSucc 891576, Int.negSucc 35508833, Int.negSucc 11430135, Int.ofNat 31089026, Int.ofNat 15864460, Int.negSucc 35598744, Int.negSucc 38206915,
    Int.ofNat 13981054, Int.ofNat 36524234, Int.negSucc 7835616, Int.negSucc 50875229, Int.negSucc 22169438, Int.ofNat 36432047, Int.ofNat 43639838, Int.negSucc 2554078,
    Int.negSucc 64144573, Int.ofNat 37679138, Int.negSucc 2561788, Int.ofNat 50011525, Int.ofNat 23879925, Int.negSucc 208442740, Int.ofNat 191959229, Int.negSucc 114931911,
    Int.ofNat 138391174, Int.negSucc 83874051, Int.ofNat 40944795, Int.negSucc 140766649, Int.ofNat 152524458, Int.ofNat 5946054, Int.negSucc 111836094, Int.ofNat 116444112,
    Int.negSucc 164759417, Int.ofNat 251484399, Int.negSucc 239453037, Int.ofNat 102811595, Int.ofNat 49334099, Int.negSucc 123559272, Int.ofNat 117150786, Int.negSucc 76257676,
    Int.ofNat 38397226, Int.negSucc 15708590, Int.ofNat 5360832, Int.negSucc 1550980, Int.ofNat 384529, Int.negSucc 82311, Int.ofNat 15294, Int.negSucc 2475,
    Int.ofNat 349, Int.negSucc 42, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8499701, Int.ofNat 610174, Int.ofNat 18208515, Int.ofNat 5833110, Int.negSucc 15729975, Int.negSucc 7514530, Int.ofNat 19012639, Int.ofNat 19937725,
    Int.negSucc 7287545, Int.negSucc 18613653, Int.ofNat 4829389, Int.ofNat 26952385, Int.ofNat 11321153, Int.negSucc 19685816, Int.negSucc 22720136, Int.ofNat 138482,
    Int.ofNat 37146204, Int.negSucc 28302287, Int.ofNat 13536171, Int.negSucc 40001665, Int.negSucc 1877504, Int.ofNat 109885683, Int.negSucc 109160141, Int.ofNat 66752401,
    Int.negSucc 71814582, Int.ofNat 36109725, Int.negSucc 15130485, Int.ofNat 78662418, Int.negSucc 92728007, Int.ofNat 7089823, Int.ofNat 54463099, Int.negSucc 59805358,
    Int.ofNat 86096968, Int.negSucc 133070320, Int.ofNat 128342656, Int.negSucc 57002194, Int.negSucc 23730086, Int.ofNat 63890891, Int.negSucc 61334906, Int.ofNat 40174901,
    Int.negSucc 20317859, Int.ofNat 8342769, Int.negSucc 2856822, Int.ofNat 829325, Int.negSucc 206341, Int.ofNat 44340, Int.negSucc 8275, Int.ofNat 1346,
    Int.negSucc 191, Int.ofNat 23, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc4_p3 : List (List Int) := [
  [
    Int.negSucc 6018187, Int.negSucc 195348, Int.ofNat 11045244, Int.ofNat 3666959, Int.negSucc 10023412, Int.negSucc 6126725, Int.ofNat 9469293, Int.ofNat 11028178,
    Int.negSucc 4108932, Int.negSucc 11428043, Int.ofNat 794838, Int.ofNat 13791508, Int.ofNat 6718053, Int.negSucc 9064819, Int.negSucc 12955714, Int.ofNat 3989293,
    Int.ofNat 9566897, Int.ofNat 8360143, Int.negSucc 25299243, Int.ofNat 14247117, Int.negSucc 27284363, Int.ofNat 56035425, Int.negSucc 36326120, Int.ofNat 19584895,
    Int.negSucc 40758701, Int.ofNat 38653569, Int.negSucc 21868349, Int.ofNat 26945526, Int.negSucc 15431260, Int.negSucc 22771493, Int.ofNat 39801102, Int.negSucc 34812713,
    Int.ofNat 46034502, Int.negSucc 67213065, Int.ofNat 60883352, Int.negSucc 22293747, Int.negSucc 18200829, Int.ofNat 36415339, Int.negSucc 32988148, Int.ofNat 20970930,
    Int.negSucc 10381145, Int.ofNat 4185845, Int.negSucc 1409040, Int.ofNat 402026, Int.negSucc 98196, Int.ofNat 20670, Int.negSucc 3765, Int.ofNat 594,
    Int.negSucc 81, Int.ofNat 9, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6367924, Int.negSucc 135707, Int.negSucc 11637693, Int.negSucc 3759772, Int.ofNat 10531304, Int.ofNat 6149567, Int.negSucc 10522405, Int.negSucc 12009395,
    Int.ofNat 4411152, Int.ofNat 12174522, Int.negSucc 1332054, Int.negSucc 15398444, Int.negSucc 7377361, Int.ofNat 10447860, Int.ofNat 13758312, Int.negSucc 2497633,
    Int.negSucc 14802007, Int.negSucc 1117594, Int.ofNat 17742925, Int.negSucc 5623896, Int.ofNat 24083831, Int.negSucc 64371733, Int.ofNat 46953269, Int.negSucc 25948920,
    Int.ofNat 44391648, Int.negSucc 38602582, Int.ofNat 23169207, Int.negSucc 37026513, Int.ofNat 28240595, Int.ofNat 17489062, Int.negSucc 41389809, Int.ofNat 38463560,
    Int.negSucc 52083160, Int.ofNat 76712561, Int.negSucc 70407215, Int.ofNat 27283158, Int.ofNat 18672143, Int.negSucc 39883819, Int.ofNat 36643052, Int.negSucc 23465945,
    Int.ofNat 11678146, Int.negSucc 4730529, Int.ofNat 1599475, Int.negSucc 458471, Int.ofNat 112553, Int.negSucc 23831, Int.ofNat 4372, Int.negSucc 696,
    Int.ofNat 96, Int.negSucc 11, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 393267, Int.ofNat 349012, Int.negSucc 1998636, Int.negSucc 789619, Int.ofNat 1517546, Int.ofNat 600189, Int.negSucc 2058498, Int.negSucc 1926833,
    Int.ofNat 800844, Int.ofNat 1665078, Int.negSucc 656722, Int.negSucc 2492538, Int.negSucc 657092, Int.ofNat 1814641, Int.ofNat 2725667, Int.negSucc 1582585,
    Int.negSucc 983918, Int.ofNat 598635, Int.negSucc 816889, Int.ofNat 5516590, Int.negSucc 4343740, Int.negSucc 6340753, Int.ofNat 9873631, Int.negSucc 7573937,
    Int.ofNat 6367617, Int.ofNat 799709, Int.negSucc 5803318, Int.negSucc 1368312, Int.ofNat 6914150, Int.negSucc 1794525, Int.negSucc 3380878, Int.ofNat 3524362,
    Int.negSucc 5108917, Int.ofNat 9264418, Int.negSucc 9883221, Int.ofNat 4837379, Int.ofNat 1562326, Int.negSucc 4991290, Int.ofNat 4957499, Int.negSucc 3310216,
    Int.ofNat 1697517, Int.negSucc 704885, Int.ofNat 243703, Int.negSucc 71348, Int.ofNat 17887, Int.negSucc 3870, Int.ofNat 727, Int.negSucc 119,
    Int.ofNat 17, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3312381, Int.negSucc 463892, Int.ofNat 7453634, Int.ofNat 2606354, Int.negSucc 6438848, Int.negSucc 3576288, Int.ofNat 6749700, Int.ofNat 7339309,
    Int.negSucc 2839315, Int.negSucc 7255976, Int.ofNat 1086896, Int.ofNat 9259645, Int.ofNat 3891996, Int.negSucc 6269549, Int.negSucc 9156626, Int.ofNat 3740718,
    Int.ofNat 5381011, Int.ofNat 3703011, Int.negSucc 11580895, Int.ofNat 1182578, Int.negSucc 8444615, Int.ofNat 33443765, Int.negSucc 27875345, Int.ofNat 17567349,
    Int.negSucc 26474060, Int.ofNat 17726691, Int.negSucc 4092746, Int.ofNat 13968323, Int.negSucc 14422191, Int.negSucc 9165342, Int.ofNat 22754572, Int.negSucc 20476372,
    Int.ofNat 27449366, Int.negSucc 41924917, Int.ofNat 39532015, Int.negSucc 15728183, Int.negSucc 10413825, Int.ofNat 22747404, Int.negSucc 21058681, Int.ofNat 13553312,
    Int.negSucc 6771229, Int.ofNat 2751846, Int.negSucc 933126, Int.ofNat 268160, Int.negSucc 65986, Int.ofNat 14001, Int.negSucc 2573, Int.ofNat 411,
    Int.negSucc 56, Int.ofNat 6, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1103206, Int.ofNat 439145, Int.negSucc 2191659, Int.negSucc 846759, Int.ofNat 1981568, Int.ofNat 1491424, Int.negSucc 1264272, Int.negSucc 1673104,
    Int.ofNat 739108, Int.ofNat 2028465, Int.ofNat 360753, Int.negSucc 1651159, Int.negSucc 850615, Int.ofNat 715711, Int.ofNat 2489953, Int.negSucc 3085473,
    Int.ofNat 4149744, Int.negSucc 10966614, Int.ofNat 15379831, Int.negSucc 13407501, Int.ofNat 9934317, Int.negSucc 4091403, Int.negSucc 2774082, Int.ofNat 1742135,
    Int.ofNat 6490842, Int.negSucc 9469580, Int.ofNat 2969071, Int.ofNat 5769419, Int.negSucc 11146648, Int.ofNat 11752396, Int.negSucc 8203549, Int.ofNat 4579713,
    Int.negSucc 4452397, Int.ofNat 5674936, Int.negSucc 4112545, Int.negSucc 226528, Int.ofNat 4019585, Int.negSucc 5120163, Int.ofNat 4055489, Int.negSucc 2386681,
    Int.ofNat 1113301, Int.negSucc 425165, Int.ofNat 135391, Int.negSucc 36323, Int.ofNat 8246, Int.negSucc 1582, Int.ofNat 254, Int.negSucc 33,
    Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1384100, Int.negSucc 237989, Int.negSucc 3564214, Int.negSucc 1124995, Int.ofNat 2944700, Int.ofNat 1039371, Int.negSucc 4332008, Int.negSucc 4257223,
    Int.ofNat 1502948, Int.ofNat 3634434, Int.negSucc 1560946, Int.negSucc 6075415, Int.negSucc 2318031, Int.ofNat 4729914, Int.ofNat 4688249, Int.ofNat 1271549,
    Int.negSucc 11393010, Int.ofNat 13406737, Int.negSucc 12848640, Int.ofNat 19479115, Int.negSucc 7379710, Int.negSucc 24820011, Int.ofNat 30143657, Int.negSucc 18960474,
    Int.ofNat 14617785, Int.negSucc 1939501, Int.negSucc 733512, Int.negSucc 21862211, Int.ofNat 30518941, Int.negSucc 9512461, Int.negSucc 8554838, Int.ofNat 11989973,
    Int.negSucc 18678849, Int.ofNat 30276941, Int.negSucc 30455618, Int.ofNat 14978480, Int.ofNat 3512661, Int.negSucc 13294212, Int.ofNat 13358192, Int.negSucc 8940062,
    Int.ofNat 4587703, Int.negSucc 1906265, Int.ofNat 659845, Int.negSucc 193585, Int.ofNat 48694, Int.negSucc 10589, Int.ofNat 2003, Int.negSucc 331,
    Int.ofNat 48, Int.negSucc 6, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1181891, Int.negSucc 65488, Int.ofNat 3451123, Int.ofNat 1183828, Int.negSucc 2807791, Int.negSucc 1108623, Int.ofNat 3876745, Int.ofNat 3816803,
    Int.negSucc 1413470, Int.negSucc 3329262, Int.ofNat 1269925, Int.ofNat 5248007, Int.ofNat 1895423, Int.negSucc 3966552, Int.negSucc 4543688, Int.ofNat 214639,
    Int.ofNat 7406339, Int.negSucc 7822799, Int.ofNat 7106687, Int.negSucc 13764338, Int.ofNat 5754558, Int.ofNat 19364618, Int.negSucc 23686252, Int.ofNat 15489136,
    Int.negSucc 12986831, Int.ofNat 1811495, Int.ofNat 2873539, Int.ofNat 14149439, Int.negSucc 21748810, Int.ofNat 5762578, Int.ofNat 7902064, Int.negSucc 9793415,
    Int.ofNat 14846601, Int.negSucc 24414821, Int.ofNat 24674393, Int.negSucc 11899134, Int.negSucc 3400464, Int.ofNat 11422178, Int.negSucc 11339613, Int.ofNat 7551930,
    Int.negSucc 3863238, Int.ofNat 1601092, Int.negSucc 552830, Int.ofNat 161758, Int.negSucc 40566, Int.ofNat 8790, Int.negSucc 1655, Int.ofNat 272,
    Int.negSucc 39, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 507401, Int.ofNat 325559, Int.ofNat 184541, Int.negSucc 57193, Int.negSucc 319872, Int.negSucc 253549, Int.ofNat 193286, Int.ofNat 379115,
    Int.negSucc 73757, Int.negSucc 467411, Int.negSucc 64252, Int.ofNat 588158, Int.ofNat 540728, Int.negSucc 425232, Int.negSucc 48070, Int.negSucc 1106166,
    Int.ofNat 2508512, Int.negSucc 1844051, Int.ofNat 234864, Int.ofNat 892822, Int.negSucc 3714651, Int.ofNat 5277304, Int.negSucc 2408995, Int.ofNat 348613,
    Int.negSucc 1905270, Int.ofNat 4165939, Int.negSucc 5892201, Int.ofNat 5986804, Int.negSucc 2917583, Int.negSucc 994967, Int.ofNat 2602474, Int.negSucc 2917999,
    Int.ofNat 4083042, Int.negSucc 5182211, Int.ofNat 4222936, Int.negSucc 1478834, Int.negSucc 1065962, Int.ofNat 2124598, Int.negSucc 1891621, Int.ofNat 1184639,
    Int.negSucc 579203, Int.ofNat 231179, Int.negSucc 77189, Int.ofNat 21892, Int.negSucc 5328, Int.ofNat 1121, Int.negSucc 204, Int.ofNat 32,
    Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc4_p4 : List (List Int) := [
  [
    Int.ofNat 1284185, Int.negSucc 395282, Int.negSucc 2298357, Int.negSucc 632949, Int.ofNat 2052602, Int.ofNat 887396, Int.negSucc 2691871, Int.negSucc 2830625,
    Int.ofNat 956384, Int.ofNat 2573117, Int.negSucc 811059, Int.negSucc 4041508, Int.negSucc 1826012, Int.ofNat 3088045, Int.ofNat 2833807, Int.ofNat 1508387,
    Int.negSucc 8400612, Int.ofNat 8602282, Int.negSucc 6658057, Int.ofNat 9548949, Int.negSucc 438627, Int.negSucc 18857871, Int.ofNat 19036674, Int.negSucc 10974079,
    Int.ofNat 10297530, Int.negSucc 5219193, Int.ofNat 4841236, Int.negSucc 17261873, Int.ofNat 19228512, Int.negSucc 3901588, Int.negSucc 7547402, Int.ofNat 9577089,
    Int.negSucc 14366991, Int.ofNat 21952615, Int.negSucc 21136901, Int.ofNat 9756241, Int.ofNat 3130066, Int.negSucc 9649184, Int.ofNat 9426554, Int.negSucc 6220855,
    Int.ofNat 3161524, Int.negSucc 1303465, Int.ofNat 448115, Int.negSucc 130636, Int.ofNat 32659, Int.negSucc 7058, Int.ofNat 1326, Int.negSucc 217,
    Int.ofNat 31, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 532396, Int.ofNat 249080, Int.ofNat 1292924, Int.ofNat 359469, Int.negSucc 1066696, Int.negSucc 255918, Int.ofNat 1824987, Int.ofNat 1748754,
    Int.negSucc 578235, Int.negSucc 1407424, Int.ofNat 784318, Int.ofNat 2639965, Int.ofNat 1024171, Int.negSucc 2154701, Int.negSucc 1738550, Int.negSucc 1367370,
    Int.ofNat 6549373, Int.negSucc 8634769, Int.ofNat 8902853, Int.negSucc 11434275, Int.ofNat 4625453, Int.ofNat 11789186, Int.negSucc 15028866, Int.ofNat 9236645,
    Int.negSucc 5961470, Int.negSucc 108674, Int.negSucc 160903, Int.ofNat 12363731, Int.negSucc 16856305, Int.ofNat 6447355, Int.ofNat 2940506, Int.negSucc 5271649,
    Int.ofNat 8633691, Int.negSucc 14031385, Int.ofNat 14235459, Int.negSucc 7311860, Int.negSucc 1087531, Int.ofNat 5647285, Int.negSucc 5832993, Int.ofNat 3949896,
    Int.negSucc 2042430, Int.ofNat 853886, Int.negSucc 297238, Int.ofNat 87696, Int.negSucc 22191, Int.ofNat 4858, Int.negSucc 926, Int.ofNat 154,
    Int.negSucc 22, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 576719, Int.negSucc 16270, Int.ofNat 687045, Int.ofNat 216410, Int.negSucc 712262, Int.negSucc 614372, Int.ofNat 292402, Int.ofNat 536378,
    Int.negSucc 220057, Int.negSucc 754229, Int.negSucc 265312, Int.ofNat 512402, Int.ofNat 426821, Int.negSucc 169304, Int.negSucc 661527, Int.ofNat 726576,
    Int.negSucc 1115401, Int.ofNat 4141048, Int.negSucc 6546631, Int.ofNat 6772482, Int.negSucc 6024612, Int.ofNat 2489713, Int.ofNat 1802215, Int.negSucc 1666169,
    Int.negSucc 2469477, Int.ofNat 5491650, Int.negSucc 4020198, Int.negSucc 713288, Int.ofNat 4783223, Int.negSucc 5539761, Int.ofNat 3821276, Int.negSucc 2393791,
    Int.ofNat 2463121, Int.negSucc 2681601, Int.ofNat 1604662, Int.ofNat 353481, Int.negSucc 1808378, Int.ofNat 2095994, Int.negSucc 1576163, Int.ofNat 891828,
    Int.negSucc 401767, Int.ofNat 148274, Int.negSucc 45531, Int.ofNat 11718, Int.negSucc 2527, Int.ofNat 452, Int.negSucc 65, Int.ofNat 6,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 885409, Int.negSucc 157984, Int.negSucc 1320013, Int.negSucc 374283, Int.ofNat 1250616, Int.ofNat 744030, Int.negSucc 1212207, Int.negSucc 1430283,
    Int.ofNat 507284, Int.ofNat 1479988, Int.negSucc 130249, Int.negSucc 1880788, Int.negSucc 988806, Int.ofNat 1291946, Int.ofNat 1497819, Int.ofNat 145227,
    Int.negSucc 2549764, Int.ofNat 624501, Int.ofNat 1751340, Int.negSucc 868469, Int.ofNat 3942660, Int.negSucc 8974892, Int.ofNat 6118305, Int.negSucc 3079727,
    Int.ofNat 5591093, Int.negSucc 5757067, Int.ofNat 4736753, Int.negSucc 6323583, Int.ofNat 4260830, Int.ofNat 2188843, Int.negSucc 5461859, Int.ofNat 5317365,
    Int.negSucc 7216327, Int.ofNat 10254421, Int.negSucc 9193442, Int.ofNat 3505883, Int.ofNat 2407490, Int.negSucc 5095258, Int.ofNat 4661258, Int.negSucc 2976359,
    Int.ofNat 1478018, Int.negSucc 597709, Int.ofNat 201838, Int.negSucc 57801, Int.ofNat 14182, Int.negSucc 3002, Int.ofNat 551, Int.negSucc 87,
    Int.ofNat 12, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 350757, Int.ofNat 202845, Int.ofNat 432273, Int.ofNat 74997, Int.negSucc 421541, Int.negSucc 167373, Int.ofNat 582438, Int.ofNat 629513,
    Int.negSucc 191741, Int.negSucc 570890, Int.ofNat 193838, Int.ofNat 957995, Int.ofNat 489230, Int.negSucc 761142, Int.negSucc 502807, Int.negSucc 792389,
    Int.ofNat 2759441, Int.negSucc 3067488, Int.ofNat 2510291, Int.negSucc 2774003, Int.negSucc 186395, Int.ofNat 5319731, Int.negSucc 5116101, Int.ofNat 2732141,
    Int.negSucc 2439391, Int.ofNat 1635451, Int.negSucc 2353157, Int.ofNat 5730672, Int.negSucc 5769413, Int.ofNat 1371705, Int.ofNat 1856328, Int.negSucc 2629197,
    Int.ofNat 3999377, Int.negSucc 5896317, Int.ofNat 5564615, Int.negSucc 2582056, Int.negSucc 723704, Int.ofNat 2390285, Int.negSucc 2348272, Int.ofNat 1552122,
    Int.negSucc 789498, Int.ofNat 325793, Int.negSucc 112135, Int.ofNat 32743, Int.negSucc 8204, Int.ofNat 1778, Int.negSucc 335, Int.ofNat 55,
    Int.negSucc 8, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 289725, Int.negSucc 139492, Int.ofNat 634271, Int.ofNat 250501, Int.negSucc 561712, Int.negSucc 410010, Int.ofNat 385563, Int.ofNat 488140,
    Int.negSucc 216018, Int.negSucc 574248, Int.negSucc 79516, Int.ofNat 489711, Int.ofNat 230578, Int.negSucc 225312, Int.negSucc 736932, Int.ofNat 900265,
    Int.negSucc 1162434, Int.ofNat 2986444, Int.negSucc 4119818, Int.ofNat 3436719, Int.negSucc 2449441, Int.ofNat 1097458, Int.ofNat 582647, Int.negSucc 304855,
    Int.negSucc 1834718, Int.ofNat 2390927, Int.negSucc 469316, Int.negSucc 1699650, Int.ofNat 2913612, Int.negSucc 3085653, Int.ofNat 2206592, Int.negSucc 1221606,
    Int.ofNat 1195232, Int.negSucc 1602502, Int.ofNat 1230980, Int.negSucc 19318, Int.negSucc 1087453, Int.ofNat 1439387, Int.negSucc 1159508, Int.ofNat 690204,
    Int.negSucc 325022, Int.ofNat 125242, Int.negSucc 40255, Int.ofNat 10912, Int.negSucc 2508, Int.ofNat 489, Int.negSucc 80, Int.ofNat 10,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 443662, Int.ofNat 53823, Int.negSucc 781078, Int.negSucc 269132, Int.ofNat 719043, Int.ofNat 490735, Int.negSucc 566019, Int.negSucc 703447,
    Int.ofNat 278848, Int.ofNat 786473, Int.ofNat 38585, Int.negSucc 812769, Int.negSucc 421523, Int.ofNat 473485, Int.ofNat 889124, Int.negSucc 596173,
    Int.ofNat 204074, Int.negSucc 2066802, Int.ofNat 3549623, Int.negSucc 2907973, Int.ofNat 2970302, Int.negSucc 3077932, Int.ofNat 987977, Int.negSucc 432181,
    Int.ofNat 2720922, Int.negSucc 3334949, Int.ofNat 1742124, Int.negSucc 397342, Int.negSucc 1177741, Int.ofNat 2918854, Int.negSucc 3027803, Int.ofNat 2253699,
    Int.negSucc 2707303, Int.ofNat 3731892, Int.negSucc 3158362, Int.ofNat 846423, Int.ofNat 1418376, Int.negSucc 2324070, Int.ofNat 2000631, Int.negSucc 1237001,
    Int.ofNat 599929, Int.negSucc 237602, Int.ofNat 78596, Int.negSucc 22016, Int.ofNat 5268, Int.negSucc 1082, Int.ofNat 191, Int.negSucc 29,
    Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 168943, Int.ofNat 5677, Int.ofNat 132899, Int.ofNat 36461, Int.negSucc 164026, Int.negSucc 177325, Int.negSucc 1969, Int.ofNat 87452,
    Int.negSucc 33673, Int.negSucc 171681, Int.negSucc 120810, Int.ofNat 51278, Int.ofNat 111809, Int.ofNat 31168, Int.negSucc 90241, Int.ofNat 164351,
    Int.negSucc 416204, Int.ofNat 1402966, Int.negSucc 2209162, Int.ofNat 2504150, Int.negSucc 2196713, Int.ofNat 506428, Int.ofNat 1095231, Int.negSucc 942114,
    Int.negSucc 489586, Int.ofNat 1834687, Int.negSucc 1587167, Int.negSucc 320571, Int.ofNat 1928290, Int.negSucc 1923222, Int.ofNat 1091387, Int.negSucc 602032,
    Int.ofNat 551970, Int.negSucc 435954, Int.ofNat 58240, Int.ofNat 346044, Int.negSucc 522433, Int.ofNat 454845, Int.negSucc 284837, Int.ofNat 137058,
    Int.negSucc 51852, Int.ofNat 15361, Int.negSucc 3401, Int.ofNat 457, Int.ofNat 22, Int.negSucc 36, Int.ofNat 13, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc4_p5 : List (List Int) := [
  [
    Int.negSucc 108818, Int.negSucc 53627, Int.ofNat 428613, Int.ofNat 162165, Int.negSucc 335417, Int.negSucc 137328, Int.ofNat 449645, Int.ofNat 432708,
    Int.negSucc 171837, Int.negSucc 378424, Int.ofNat 140167, Int.ofNat 569910, Int.ofNat 175647, Int.negSucc 418256, Int.negSucc 574715, Int.ofNat 235676,
    Int.ofNat 432926, Int.negSucc 361561, Int.ofNat 335094, Int.negSucc 1262335, Int.ofNat 775651, Int.ofNat 1707016, Int.negSucc 2322577, Int.ofNat 1662950,
    Int.negSucc 1440212, Int.ofNat 17300, Int.ofNat 886473, Int.ofNat 763894, Int.negSucc 1804449, Int.ofNat 425117, Int.ofNat 835102, Int.negSucc 913584,
    Int.ofNat 1345703, Int.negSucc 2326841, Int.ofNat 2414819, Int.negSucc 1162819, Int.negSucc 377648, Int.ofNat 1190497, Int.negSucc 1176748, Int.ofNat 783125,
    Int.negSucc 400561, Int.ofNat 165981, Int.negSucc 57285, Int.ofNat 16747, Int.negSucc 4194, Int.ofNat 906, Int.negSucc 170, Int.ofNat 27,
    Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 137859, Int.ofNat 89871, Int.negSucc 379988, Int.negSucc 154631, Int.ofNat 322703, Int.ofNat 212337, Int.negSucc 275022, Int.negSucc 316596,
    Int.ofNat 133319, Int.ofNat 338002, Int.ofNat 1333, Int.negSucc 345804, Int.negSucc 138292, Int.ofNat 193920, Int.ofNat 464143, Int.negSucc 465043,
    Int.ofNat 435243, Int.negSucc 1236980, Int.ofNat 1705552, Int.negSucc 1151608, Int.ofNat 792833, Int.negSucc 785298, Int.ofNat 237497, Int.negSucc 223103,
    Int.ofNat 1075666, Int.negSucc 927031, Int.negSucc 156629, Int.ofNat 678858, Int.negSucc 883611, Int.ofNat 1217243, Int.negSucc 1095858, Int.ofNat 665568,
    Int.negSucc 748198, Int.ofNat 1171035, Int.negSucc 1064498, Int.ofNat 278763, Int.ofNat 543613, Int.negSucc 883437, Int.ofNat 763825, Int.negSucc 474429,
    Int.ofNat 230938, Int.negSucc 91711, Int.ofNat 30388, Int.negSucc 8516, Int.ofNat 2036, Int.negSucc 417, Int.ofNat 73, Int.negSucc 11,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1014, Int.negSucc 87928, Int.negSucc 38025, Int.ofNat 13547, Int.ofNat 12793, Int.negSucc 90701, Int.negSucc 203487, Int.negSucc 143585,
    Int.ofNat 41305, Int.ofNat 58020, Int.negSucc 167494, Int.negSucc 292447, Int.negSucc 80512, Int.ofNat 293588, Int.ofNat 91880, Int.ofNat 427161,
    Int.negSucc 1331695, Int.ofNat 2239653, Int.negSucc 2672950, Int.ofNat 2963485, Int.negSucc 1634522, Int.negSucc 1546672, Int.ofNat 2757867, Int.negSucc 1784674,
    Int.ofNat 534283, Int.ofNat 791368, Int.negSucc 305600, Int.negSucc 2393977, Int.ofNat 3638317, Int.negSucc 2026741, Int.ofNat 172597, Int.ofNat 525964,
    Int.negSucc 1048837, Int.ofNat 1779561, Int.negSucc 1930189, Int.ofNat 1183034, Int.negSucc 154779, Int.negSucc 484385, Int.ofNat 602780, Int.negSucc 438755,
    Int.ofNat 237372, Int.negSucc 102796, Int.ofNat 36908, Int.negSucc 11213, Int.ofNat 2922, Int.negSucc 659, Int.ofNat 129, Int.negSucc 22,
    Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 95357, Int.ofNat 44177, Int.ofNat 301838, Int.ofNat 88333, Int.negSucc 234011, Int.negSucc 36845, Int.ofNat 428389, Int.ofNat 386921,
    Int.negSucc 138794, Int.negSucc 299501, Int.ofNat 197959, Int.ofNat 584943, Int.ofNat 192963, Int.negSucc 482883, Int.negSucc 421993, Int.negSucc 204804,
    Int.ofNat 1312737, Int.negSucc 1853162, Int.ofNat 2046625, Int.negSucc 2760177, Int.ofNat 1399206, Int.ofNat 2398340, Int.negSucc 3454161, Int.ofNat 2269647,
    Int.negSucc 1360541, Int.negSucc 307077, Int.ofNat 443624, Int.ofNat 2429908, Int.negSucc 3761476, Int.ofNat 1595165, Int.ofNat 539522, Int.negSucc 1082288,
    Int.ofNat 1770047, Int.negSucc 2937031, Int.ofNat 3043247, Int.negSucc 1609000, Int.negSucc 185654, Int.ofNat 1183414, Int.negSucc 1243301, Int.ofNat 849134,
    Int.negSucc 441742, Int.ofNat 185603, Int.negSucc 64895, Int.ofNat 19225, Int.negSucc 4884, Int.ofNat 1073, Int.negSucc 205, Int.ofNat 34,
    Int.negSucc 5, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 33828, Int.ofNat 17497, Int.negSucc 172822, Int.negSucc 64960, Int.ofNat 130781, Int.ofNat 40329, Int.negSucc 204299, Int.negSucc 189207,
    Int.ofNat 71794, Int.ofNat 153694, Int.negSucc 79050, Int.negSucc 261740, Int.negSucc 77114, Int.ofNat 202850, Int.ofNat 240263, Int.negSucc 39893,
    Int.negSucc 342048, Int.ofNat 453590, Int.negSucc 526402, Int.ofNat 950664, Int.negSucc 595569, Int.negSucc 827584, Int.ofNat 1268909, Int.negSucc 884893,
    Int.ofNat 598459, Int.ofNat 180727, Int.negSucc 480699, Int.negSucc 572327, Int.ofNat 1205535, Int.negSucc 477571, Int.negSucc 260095, Int.ofNat 381371,
    Int.negSucc 619415, Int.ofNat 1112814, Int.negSucc 1189464, Int.ofNat 619523, Int.ofNat 111551, Int.negSucc 515719, Int.ofNat 531127, Int.negSucc 359951,
    Int.ofNat 186307, Int.negSucc 77933, Int.ofNat 27126, Int.negSucc 7996, Int.ofNat 2019, Int.negSucc 440, Int.ofNat 83, Int.negSucc 13,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 102838, Int.negSucc 65750, Int.negSucc 151101, Int.negSucc 27749, Int.ofNat 136132, Int.ofNat 38129, Int.negSucc 211115, Int.negSucc 208097,
    Int.ofNat 70982, Int.ofNat 179519, Int.negSucc 84034, Int.negSucc 320799, Int.negSucc 139963, Int.ofNat 260723, Int.ofNat 188492, Int.ofNat 210334,
    Int.negSucc 854334, Int.ofNat 1031434, Int.negSucc 943810, Int.ofNat 1129199, Int.negSucc 212400, Int.negSucc 1660404, Int.ofNat 1844277, Int.negSucc 1099702,
    Int.ofNat 852284, Int.negSucc 352028, Int.ofNat 479362, Int.negSucc 1762842, Int.ofNat 2014597, Int.negSucc 610783, Int.negSucc 540674, Int.ofNat 835865,
    Int.negSucc 1261447, Int.ofNat 1877349, Int.negSucc 1805209, Int.ofNat 869030, Int.ofNat 199034, Int.negSucc 753296, Int.ofNat 754163, Int.negSucc 503550,
    Int.ofNat 258069, Int.negSucc 107181, Int.ofNat 37110, Int.negSucc 10898, Int.ofNat 2746, Int.negSucc 598, Int.ofNat 113, Int.negSucc 18,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 147336, Int.ofNat 72873, Int.ofNat 300909, Int.ofNat 76441, Int.negSucc 253454, Int.negSucc 68370, Int.ofNat 404760, Int.ofNat 388227,
    Int.negSucc 136244, Int.negSucc 324628, Int.ofNat 164478, Int.ofNat 582566, Int.ofNat 227504, Int.negSucc 470088, Int.negSucc 394309, Int.negSucc 257945,
    Int.ofNat 1352305, Int.negSucc 1696681, Int.ofNat 1663471, Int.negSucc 2187299, Int.ofNat 751179, Int.ofNat 2666921, Int.negSucc 3251363, Int.ofNat 2027489,
    Int.negSucc 1462035, Int.ofNat 258814, Int.negSucc 248401, Int.ofNat 2675877, Int.negSucc 3475963, Int.ofNat 1183685, Int.ofNat 818956, Int.negSucc 1299846,
    Int.ofNat 2009974, Int.negSucc 3135356, Int.ofNat 3108692, Int.negSucc 1543410, Int.negSucc 307099, Int.ofNat 1290272, Int.negSucc 1308765, Int.ofNat 879556,
    Int.negSucc 452723, Int.ofNat 188638, Int.negSucc 65484, Int.ofNat 19272, Int.negSucc 4865, Int.ofNat 1062, Int.negSucc 201, Int.ofNat 33,
    Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 44378, Int.negSucc 35144, Int.negSucc 136347, Int.negSucc 35271, Int.ofNat 104419, Int.ofNat 3153, Int.negSucc 217562, Int.negSucc 191961,
    Int.ofNat 66324, Int.ofNat 141200, Int.negSucc 111235, Int.negSucc 302499, Int.negSucc 100374, Int.ofNat 257706, Int.ofNat 195339, Int.ofNat 167815,
    Int.negSucc 801395, Int.ofNat 1176336, Int.negSucc 1317382, Int.ofNat 1660368, Int.negSucc 837016, Int.negSucc 1319193, Int.ofNat 1943504, Int.negSucc 1259913,
    Int.ofNat 678961, Int.ofNat 231434, Int.negSucc 193638, Int.negSucc 1479282, Int.ofNat 2227747, Int.negSucc 1007117, Int.negSucc 220167, Int.ofNat 568222,
    Int.negSucc 958136, Int.ofNat 1587251, Int.negSucc 1651001, Int.ofNat 894134, Int.ofNat 61767, Int.negSucc 601607, Int.ofNat 644938, Int.negSucc 444091,
    Int.ofNat 232230, Int.negSucc 97977, Int.ofNat 34385, Int.negSucc 10224, Int.ofNat 2607, Int.negSucc 575, Int.ofNat 110, Int.negSucc 18,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc4_p6 : List (List Int) := [
  [
    Int.ofNat 94778, Int.negSucc 16196, Int.negSucc 139534, Int.negSucc 39396, Int.ofNat 132160, Int.ofNat 79901, Int.negSucc 123295, Int.negSucc 145931,
    Int.ofNat 53656, Int.ofNat 153894, Int.negSucc 10072, Int.negSucc 189199, Int.negSucc 99311, Int.ofNat 127482, Int.ofNat 157439, Int.negSucc 6123,
    Int.negSucc 214899, Int.negSucc 16726, Int.ofNat 278161, Int.negSucc 188404, Int.ofNat 460941, Int.negSucc 895492, Int.ofNat 573482, Int.negSucc 292151,
    Int.ofNat 591807, Int.negSucc 637991, Int.ofNat 499951, Int.negSucc 579098, Int.ofNat 330779, Int.ofNat 295428, Int.negSucc 588443, Int.ofNat 554765,
    Int.negSucc 733064, Int.ofNat 1022413, Int.negSucc 902648, Int.ofNat 328335, Int.ofNat 259752, Int.negSucc 521344, Int.ofNat 471617, Int.negSucc 299464,
    Int.ofNat 148142, Int.negSucc 59720, Int.ofNat 20108, Int.negSucc 5741, Int.ofNat 1404, Int.negSucc 296, Int.ofNat 54, Int.negSucc 8,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 137726, Int.ofNat 42605, Int.ofNat 252702, Int.ofNat 69202, Int.negSucc 222072, Int.negSucc 92391, Int.ofNat 291302, Int.ofNat 299075,
    Int.negSucc 106823, Int.negSucc 272445, Int.ofNat 89186, Int.ofNat 425272, Int.ofNat 182495, Int.negSucc 324276, Int.negSucc 314181, Int.negSucc 111417,
    Int.ofNat 804997, Int.negSucc 806877, Int.ofNat 611026, Int.negSucc 952258, Int.ofNat 67178, Int.ofNat 1933795, Int.negSucc 2007160, Int.ofNat 1210177,
    Int.negSucc 1140879, Int.ofNat 555642, Int.negSucc 427842, Int.ofNat 1690317, Int.negSucc 1934774, Int.ofNat 373328, Int.ofNat 816557, Int.negSucc 1022202,
    Int.ofNat 1496965, Int.negSucc 2264902, Int.ofNat 2175071, Int.negSucc 997228, Int.negSucc 335847, Int.ofNat 1009245, Int.negSucc 983632, Int.ofNat 648821,
    Int.negSucc 329756, Int.ofNat 135988, Int.negSucc 46765, Int.ofNat 13637, Int.negSucc 3410, Int.ofNat 737, Int.negSucc 138, Int.ofNat 22,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 70536, Int.negSucc 34048, Int.negSucc 146588, Int.negSucc 37807, Int.ofNat 123247, Int.ofNat 33466, Int.negSucc 196993, Int.negSucc 189143,
    Int.ofNat 66132, Int.ofNat 157926, Int.negSucc 79987, Int.negSucc 283412, Int.negSucc 110595, Int.ofNat 228564, Int.ofNat 192394, Int.ofNat 124646,
    Int.negSucc 656484, Int.ofNat 824860, Int.negSucc 810996, Int.ofNat 1068603, Int.negSucc 372430, Int.negSucc 1290779, Int.ofNat 1577319, Int.negSucc 982701,
    Int.ofNat 705619, Int.negSucc 116347, Int.ofNat 109504, Int.negSucc 1293873, Int.ofNat 1689009, Int.negSucc 578283, Int.negSucc 393351, Int.ofNat 625671,
    Int.negSucc 971027, Int.ofNat 1520366, Int.negSucc 1510274, Int.ofNat 751186, Int.ofNat 147926, Int.negSucc 626179, Int.ofNat 635628, Int.negSucc 427305,
    Int.ofNat 219978, Int.negSucc 91668, Int.ofNat 31823, Int.negSucc 9366, Int.ofNat 2364, Int.negSucc 516, Int.ofNat 98, Int.negSucc 16,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 22842, Int.ofNat 9745, Int.negSucc 29713, Int.negSucc 12299, Int.ofNat 31244, Int.ofNat 33340, Int.negSucc 1154, Int.negSucc 15466,
    Int.ofNat 7435, Int.ofNat 29876, Int.ofNat 21994, Int.negSucc 4136, Int.negSucc 12487, Int.negSucc 11515, Int.ofNat 26682, Int.negSucc 66668,
    Int.ofNat 146166, Int.negSucc 337602, Int.ofNat 464680, Int.negSucc 481883, Int.ofNat 349997, Int.ofNat 10445, Int.negSucc 265324, Int.ofNat 189864,
    Int.ofNat 67487, Int.negSucc 269532, Int.ofNat 159240, Int.ofNat 217545, Int.negSucc 457248, Int.ofNat 371527, Int.negSucc 169645, Int.ofNat 57195,
    Int.negSucc 23548, Int.negSucc 11786, Int.ofNat 62106, Int.negSucc 93064, Int.ofNat 86795, Int.negSucc 57474, Int.ofNat 27876, Int.negSucc 9503,
    Int.ofNat 1725, Int.ofNat 345, Int.negSucc 453, Int.ofNat 228, Int.negSucc 82, Int.ofNat 23, Int.negSucc 5, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 67971, Int.ofNat 8036, Int.ofNat 124738, Int.ofNat 38162, Int.negSucc 111484, Int.negSucc 58664, Int.ofNat 122684, Int.ofNat 133885,
    Int.negSucc 49271, Int.negSucc 130874, Int.ofNat 24186, Int.ofNat 178248, Int.ofNat 81070, Int.negSucc 126613, Int.negSucc 150210, Int.ofNat 4500,
    Int.ofNat 227319, Int.negSucc 111808, Int.negSucc 37859, Int.negSucc 106767, Int.negSucc 160174, Int.ofNat 765933, Int.negSucc 658148, Int.ofNat 385153,
    Int.negSucc 506345, Int.ofNat 366690, Int.negSucc 227518, Int.ofNat 524192, Int.negSucc 503529, Int.negSucc 69130, Int.ofNat 429493, Int.negSucc 440904,
    Int.ofNat 611542, Int.negSucc 907583, Int.ofNat 847417, Int.negSucc 351988, Int.negSucc 188115, Int.ofNat 446473, Int.negSucc 418935, Int.ofNat 271256,
    Int.negSucc 136086, Int.ofNat 55512, Int.negSucc 18896, Int.ofNat 5453, Int.negSucc 1348, Int.ofNat 288, Int.negSucc 53, Int.ofNat 8,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 56047, Int.negSucc 12090, Int.negSucc 109070, Int.negSucc 32002, Int.ofNat 95215, Int.ofNat 42310, Int.negSucc 120133, Int.negSucc 124484,
    Int.ofNat 45043, Int.ofNat 114838, Int.negSucc 33939, Int.negSucc 173202, Int.negSucc 73726, Int.ofNat 129645, Int.ofNat 135648, Int.ofNat 25361,
    Int.negSucc 289088, Int.ofNat 263637, Int.negSucc 175751, Int.ofNat 326924, Int.negSucc 5641, Int.negSucc 755013, Int.ofNat 767802, Int.negSucc 465839,
    Int.ofNat 466000, Int.negSucc 234143, Int.ofNat 146459, Int.negSucc 611444, Int.ofNat 703374, Int.negSucc 103101, Int.negSucc 343057, Int.ofNat 405563,
    Int.negSucc 588209, Int.ofNat 895240, Int.negSucc 859869, Int.ofNat 388253, Int.ofNat 144616, Int.negSucc 411716, Int.ofNat 398355, Int.negSucc 261883,
    Int.ofNat 132790, Int.negSucc 54652, Int.ofNat 18758, Int.negSucc 5459, Int.ofNat 1362, Int.negSucc 293, Int.ofNat 55, Int.negSucc 8,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 20548, Int.ofNat 7782, Int.ofNat 42423, Int.ofNat 11570, Int.negSucc 36023, Int.negSucc 11920, Int.ofNat 53444, Int.ofNat 52439,
    Int.negSucc 18565, Int.negSucc 45152, Int.ofNat 19775, Int.ofNat 76727, Int.ofNat 30564, Int.negSucc 60540, Int.negSucc 54806, Int.negSucc 26231,
    Int.ofNat 161657, Int.negSucc 190524, Int.ofNat 177161, Int.negSucc 247314, Int.ofNat 74049, Int.ofNat 342746, Int.negSucc 400688, Int.ofNat 248646,
    Int.negSucc 195132, Int.ofNat 50492, Int.negSucc 36040, Int.ofNat 323283, Int.negSucc 412858, Int.ofNat 124146, Int.ofNat 118961, Int.negSucc 171075,
    Int.ofNat 260409, Int.negSucc 405368, Int.ofNat 399457, Int.negSucc 193817, Int.negSucc 46824, Int.ofNat 172834, Int.negSucc 172985, Int.ofNat 115552,
    Int.negSucc 59233, Int.ofNat 24598, Int.negSucc 8512, Int.ofNat 2497, Int.negSucc 628, Int.ofNat 136, Int.negSucc 25, Int.ofNat 4,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7108, Int.negSucc 2452, Int.ofNat 12535, Int.ofNat 4821, Int.negSucc 11794, Int.negSucc 9489, Int.ofNat 6634, Int.ofNat 9810,
    Int.negSucc 4035, Int.negSucc 12311, Int.negSucc 2972, Int.ofNat 9509, Int.ofNat 5908, Int.negSucc 3804, Int.negSucc 13674, Int.ofNat 15998,
    Int.negSucc 22069, Int.ofNat 65472, Int.negSucc 95657, Int.ofNat 88355, Int.negSucc 70499, Int.ofNat 28397, Int.ofNat 22749, Int.negSucc 18428,
    Int.negSucc 36561, Int.ofNat 64264, Int.negSucc 30657, Int.negSucc 28244, Int.ofNat 70357, Int.negSucc 76092, Int.ofNat 51642, Int.negSucc 28685,
    Int.ofNat 29023, Int.negSucc 36483, Int.ofNat 25530, Int.ofNat 2136, Int.negSucc 25435, Int.ofNat 31699, Int.negSucc 24778, Int.ofNat 14425,
    Int.negSucc 6660, Int.ofNat 2517, Int.negSucc 792, Int.ofNat 209, Int.negSucc 46, Int.ofNat 8, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc4_p7 : List (List Int) := [
  [
    Int.ofNat 16856, Int.negSucc 483, Int.negSucc 33118, Int.negSucc 10704, Int.ofNat 29288, Int.ofNat 15859, Int.negSucc 31483, Int.negSucc 34468,
    Int.ofNat 12862, Int.ofNat 33899, Int.negSucc 5659, Int.negSucc 44963, Int.negSucc 20073, Int.ofNat 31355, Int.ofNat 40107, Int.negSucc 6846,
    Int.negSucc 46639, Int.ofNat 11577, Int.ofNat 27069, Int.ofNat 13752, Int.ofNat 42592, Int.negSucc 182952, Int.ofNat 153938, Int.negSucc 91434,
    Int.ofNat 127660, Int.negSucc 91519, Int.ofNat 46074, Int.negSucc 110156, Int.ofNat 105891, Int.ofNat 28268, Int.negSucc 109644, Int.ofNat 107212,
    Int.negSucc 147209, Int.ofNat 220488, Int.negSucc 206341, Int.ofNat 84303, Int.ofNat 48875, Int.negSucc 112178, Int.ofNat 104676, Int.negSucc 67600,
    Int.ofNat 33851, Int.negSucc 13785, Int.ofNat 4684, Int.negSucc 1349, Int.ofNat 333, Int.negSucc 70, Int.ofNat 13, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14066, Int.ofNat 1156, Int.ofNat 28329, Int.ofNat 8946, Int.negSucc 24783, Int.negSucc 12410, Int.ofNat 28607, Int.ofNat 30464,
    Int.negSucc 11266, Int.negSucc 29085, Int.ofNat 6496, Int.ofNat 40760, Int.ofNat 17590, Int.negSucc 29319, Int.negSucc 34837, Int.ofNat 1901,
    Int.ofNat 51927, Int.negSucc 31671, Int.ofNat 3965, Int.negSucc 41866, Int.negSucc 18112, Int.ofNat 168302, Int.negSucc 157036, Int.ofNat 95130,
    Int.negSucc 112581, Int.ofNat 67786, Int.negSucc 33590, Int.ofNat 114992, Int.negSucc 125116, Int.negSucc 3099, Int.ofNat 89978, Int.negSucc 94820,
    Int.ofNat 133489, Int.negSucc 202453, Int.ofNat 192394, Int.negSucc 82683, Int.negSucc 39370, Int.ofNat 98962, Int.negSucc 93900, Int.ofNat 61154,
    Int.negSucc 30807, Int.ofNat 12609, Int.negSucc 4305, Int.ofNat 1246, Int.negSucc 309, Int.ofNat 66, Int.negSucc 12, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7385, Int.negSucc 821, Int.negSucc 15143, Int.negSucc 4725, Int.ofNat 13153, Int.ofNat 6272, Int.negSucc 15789, Int.negSucc 16555,
    Int.ofNat 6102, Int.ofNat 15546, Int.negSucc 3975, Int.negSucc 22438, Int.negSucc 9484, Int.ofNat 16392, Int.ofNat 18794, Int.ofNat 45,
    Int.negSucc 31112, Int.ofNat 23211, Int.negSucc 10108, Int.ofNat 31366, Int.ofNat 3961, Int.negSucc 93113, Int.ofNat 91371, Int.negSucc 55941,
    Int.ofNat 61134, Int.negSucc 32852, Int.ofNat 15770, Int.negSucc 67168, Int.ofNat 76919, Int.negSucc 4659, Int.negSucc 46824, Int.ofNat 51452,
    Int.negSucc 73350, Int.ofNat 111989, Int.negSucc 107276, Int.ofNat 47232, Int.ofNat 20259, Int.negSucc 53660, Int.ofNat 51371, Int.negSucc 33605,
    Int.ofNat 16981, Int.negSucc 6968, Int.ofNat 2385, Int.negSucc 692, Int.ofNat 172, Int.negSucc 36, Int.ofNat 6, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2074, Int.ofNat 370, Int.ofNat 4386, Int.ofNat 1330, Int.negSucc 3756, Int.negSucc 1604, Int.ofNat 4859, Int.ofNat 4944,
    Int.negSucc 1817, Int.negSucc 4500, Int.ofNat 1441, Int.ofNat 6868, Int.ofNat 2787, Int.negSucc 5159, Int.negSucc 5541, Int.negSucc 608,
    Int.ofNat 10907, Int.negSucc 10286, Int.ofNat 7456, Int.negSucc 14174, Int.ofNat 2083, Int.ofNat 28803, Int.negSucc 30769, Int.ofNat 19188,
    Int.negSucc 18333, Int.ofNat 7665, Int.negSucc 3381, Int.ofNat 22735, Int.negSucc 28013, Int.ofNat 4937, Int.ofNat 12884, Int.negSucc 15410,
    Int.ofNat 22440, Int.negSucc 34609, Int.ofNat 33594, Int.negSucc 15396, Int.negSucc 5429, Int.ofNat 15980, Int.negSucc 15552, Int.ofNat 10255,
    Int.negSucc 5211, Int.ofNat 2148, Int.negSucc 738, Int.ofNat 215, Int.negSucc 53, Int.ofNat 11, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 556, Int.negSucc 101, Int.ofNat 1033, Int.ofNat 370, Int.negSucc 950, Int.negSucc 652, Int.ofNat 772, Int.ofNat 968,
    Int.negSucc 361, Int.negSucc 1058, Int.negSucc 36, Int.ofNat 1131, Int.ofNat 596, Int.negSucc 675, Int.negSucc 1184, Int.ofNat 652,
    Int.ofNat 61, Int.ofNat 2234, Int.negSucc 4113, Int.ofNat 3216, Int.negSucc 3591, Int.ofNat 4277, Int.negSucc 1591, Int.ofNat 610,
    Int.negSucc 3433, Int.ofNat 4067, Int.negSucc 2153, Int.ofNat 944, Int.ofNat 902, Int.negSucc 3462, Int.ofNat 3837, Int.negSucc 2874,
    Int.ofNat 3622, Int.negSucc 5223, Int.ofNat 4567, Int.negSucc 1383, Int.negSucc 1821, Int.ofNat 3156, Int.negSucc 2757, Int.ofNat 1718,
    Int.negSucc 837, Int.ofNat 333, Int.negSucc 110, Int.ofNat 31, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1230, Int.negSucc 0, Int.negSucc 2465, Int.negSucc 811, Int.ofNat 2178, Int.ofNat 1192, Int.negSucc 2335, Int.negSucc 2569,
    Int.ofNat 950, Int.ofNat 2524, Int.negSucc 411, Int.negSucc 3340, Int.negSucc 1497, Int.ofNat 2322, Int.ofNat 2989, Int.negSucc 519,
    Int.negSucc 3435, Int.ofNat 809, Int.ofNat 2048, Int.ofNat 1021, Int.ofNat 3110, Int.negSucc 13458, Int.ofNat 11254, Int.negSucc 6622,
    Int.ofNat 9336, Int.negSucc 6647, Int.ofNat 3251, Int.negSucc 8009, Int.ofNat 7741, Int.ofNat 2124, Int.negSucc 8060, Int.ofNat 7815,
    Int.negSucc 10790, Int.ofNat 16281, Int.negSucc 15285, Int.ofNat 6258, Int.ofNat 3615, Int.negSucc 8314, Int.ofNat 7760, Int.negSucc 5012,
    Int.ofNat 2509, Int.negSucc 1021, Int.ofNat 347, Int.negSucc 100, Int.ofNat 24, Int.negSucc 5, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1018, Int.ofNat 20, Int.ofNat 2064, Int.ofNat 673, Int.negSucc 1814, Int.negSucc 963, Int.ofNat 2000, Int.ofNat 2173,
    Int.negSucc 803, Int.negSucc 2111, Int.ofNat 390, Int.ofNat 2852, Int.ofNat 1258, Int.negSucc 2007, Int.negSucc 2518, Int.ofNat 345,
    Int.ofNat 3164, Int.negSucc 1230, Int.negSucc 1004, Int.negSucc 1658, Int.negSucc 2082, Int.ofNat 11538, Int.negSucc 10092, Int.ofNat 6015,
    Int.negSucc 7911, Int.ofNat 5260, Int.negSucc 2514, Int.ofNat 7200, Int.negSucc 7372, Int.negSucc 1211, Int.ofNat 6633, Int.negSucc 6614,
    Int.ofNat 9208, Int.negSucc 13955, Int.ofNat 13179, Int.negSucc 5504, Int.negSucc 2954, Int.ofNat 7023, Int.negSucc 6597, Int.ofNat 4274,
    Int.negSucc 2145, Int.ofNat 875, Int.negSucc 297, Int.ofNat 85, Int.negSucc 21, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 617, Int.negSucc 14, Int.negSucc 1258, Int.negSucc 409, Int.ofNat 1104, Int.ofNat 581, Int.negSucc 1227, Int.negSucc 1328,
    Int.ofNat 491, Int.ofNat 1286, Int.negSucc 246, Int.negSucc 1748, Int.negSucc 767, Int.ofNat 1234, Int.ofNat 1538, Int.negSucc 198,
    Int.negSucc 1974, Int.ofNat 841, Int.ofNat 490, Int.ofNat 1151, Int.ofNat 1172, Int.negSucc 7073, Int.ofNat 6266, Int.negSucc 3749,
    Int.ofNat 4837, Int.negSucc 3147, Int.ofNat 1484, Int.negSucc 4464, Int.ofNat 4644, Int.ofNat 638, Int.negSucc 4020, Int.ofNat 4040,
    Int.negSucc 5638, Int.ofNat 8557, Int.negSucc 8096, Int.ofNat 3400, Int.ofNat 1787, Int.negSucc 4290, Int.ofNat 4037, Int.negSucc 2618,
    Int.ofNat 1315, Int.negSucc 536, Int.ofNat 182, Int.negSucc 52, Int.ofNat 13, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc4_p8 : List (List Int) := [
  [
    Int.negSucc 309, Int.ofNat 7, Int.ofNat 631, Int.ofNat 205, Int.negSucc 553, Int.negSucc 290, Int.ofNat 616, Int.ofNat 666,
    Int.negSucc 246, Int.negSucc 644, Int.ofNat 124, Int.ofNat 877, Int.ofNat 384, Int.negSucc 620, Int.negSucc 772, Int.ofNat 98,
    Int.ofNat 994, Int.negSucc 432, Int.negSucc 230, Int.negSucc 596, Int.negSucc 572, Int.ofNat 3547, Int.negSucc 3155, Int.ofNat 1890,
    Int.negSucc 2426, Int.ofNat 1566, Int.negSucc 733, Int.ofNat 2243, Int.negSucc 2345, Int.negSucc 306, Int.ofNat 2011, Int.negSucc 2024,
    Int.ofNat 2827, Int.negSucc 4293, Int.ofNat 4064, Int.negSucc 1709, Int.negSucc 893, Int.ofNat 2150, Int.negSucc 2025, Int.ofNat 1313,
    Int.negSucc 659, Int.ofNat 269, Int.negSucc 91, Int.ofNat 26, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 133, Int.negSucc 3, Int.negSucc 272, Int.negSucc 88, Int.ofNat 238, Int.ofNat 125, Int.negSucc 265, Int.negSucc 287,
    Int.ofNat 106, Int.ofNat 278, Int.negSucc 53, Int.negSucc 378, Int.negSucc 165, Int.ofNat 267, Int.ofNat 333, Int.negSucc 43,
    Int.negSucc 427, Int.ofNat 185, Int.ofNat 100, Int.ofNat 257, Int.ofNat 245, Int.negSucc 1528, Int.ofNat 1359, Int.negSucc 814,
    Int.ofNat 1045, Int.negSucc 674, Int.ofNat 313, Int.negSucc 964, Int.ofNat 1010, Int.ofNat 132, Int.negSucc 866, Int.ofNat 872,
    Int.negSucc 1217, Int.ofNat 1850, Int.negSucc 1751, Int.ofNat 736, Int.ofNat 385, Int.negSucc 927, Int.ofNat 873, Int.negSucc 566,
    Int.ofNat 284, Int.negSucc 116, Int.ofNat 39, Int.negSucc 11, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 50, Int.ofNat 1, Int.ofNat 103, Int.ofNat 33, Int.negSucc 90, Int.negSucc 47, Int.ofNat 100, Int.ofNat 109,
    Int.negSucc 40, Int.negSucc 105, Int.ofNat 20, Int.ofNat 143, Int.ofNat 62, Int.negSucc 101, Int.negSucc 126, Int.ofNat 16,
    Int.ofNat 161, Int.negSucc 68, Int.negSucc 39, Int.negSucc 96, Int.negSucc 93, Int.ofNat 579, Int.negSucc 514, Int.ofNat 308,
    Int.negSucc 396, Int.ofNat 256, Int.negSucc 118, Int.ofNat 364, Int.negSucc 381, Int.negSucc 51, Int.ofNat 328, Int.negSucc 330,
    Int.ofNat 461, Int.negSucc 701, Int.ofNat 663, Int.negSucc 279, Int.negSucc 146, Int.ofNat 351, Int.negSucc 331, Int.ofNat 214,
    Int.negSucc 107, Int.ofNat 44, Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 17, Int.negSucc 0, Int.negSucc 34, Int.negSucc 11, Int.ofNat 30, Int.ofNat 16, Int.negSucc 34, Int.negSucc 36,
    Int.ofNat 13, Int.ofNat 35, Int.negSucc 6, Int.negSucc 48, Int.negSucc 21, Int.ofNat 34, Int.ofNat 42, Int.negSucc 5,
    Int.negSucc 54, Int.ofNat 22, Int.ofNat 14, Int.ofNat 31, Int.ofNat 32, Int.negSucc 195, Int.ofNat 173, Int.negSucc 103,
    Int.ofNat 134, Int.negSucc 86, Int.ofNat 40, Int.negSucc 122, Int.ofNat 128, Int.ofNat 17, Int.negSucc 111, Int.ofNat 111,
    Int.negSucc 155, Int.ofNat 236, Int.negSucc 224, Int.ofNat 94, Int.ofNat 49, Int.negSucc 118, Int.ofNat 111, Int.negSucc 72,
    Int.ofNat 36, Int.negSucc 14, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5, Int.ofNat 0, Int.ofNat 10, Int.ofNat 3, Int.negSucc 9, Int.negSucc 4, Int.ofNat 10, Int.ofNat 11,
    Int.negSucc 4, Int.negSucc 10, Int.ofNat 2, Int.ofNat 14, Int.ofNat 6, Int.negSucc 10, Int.negSucc 13, Int.ofNat 1,
    Int.ofNat 16, Int.negSucc 6, Int.negSucc 4, Int.negSucc 9, Int.negSucc 9, Int.ofNat 59, Int.negSucc 52, Int.ofNat 31,
    Int.negSucc 40, Int.ofNat 26, Int.negSucc 12, Int.ofNat 37, Int.negSucc 38, Int.negSucc 5, Int.ofNat 33, Int.negSucc 33,
    Int.ofNat 47, Int.negSucc 71, Int.ofNat 68, Int.negSucc 28, Int.negSucc 15, Int.ofNat 36, Int.negSucc 33, Int.ofNat 22,
    Int.negSucc 11, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.ofNat 2, Int.ofNat 1, Int.negSucc 2, Int.negSucc 3,
    Int.ofNat 1, Int.ofNat 2, Int.negSucc 0, Int.negSucc 4, Int.negSucc 1, Int.ofNat 2, Int.ofNat 3, Int.negSucc 0,
    Int.negSucc 4, Int.ofNat 1, Int.ofNat 1, Int.ofNat 2, Int.ofNat 2, Int.negSucc 16, Int.ofNat 14, Int.negSucc 8,
    Int.ofNat 11, Int.negSucc 7, Int.ofNat 3, Int.negSucc 10, Int.ofNat 10, Int.ofNat 1, Int.negSucc 9, Int.ofNat 9,
    Int.negSucc 12, Int.ofNat 19, Int.negSucc 18, Int.ofNat 7, Int.ofNat 4, Int.negSucc 9, Int.ofNat 9, Int.negSucc 6,
    Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 4, Int.negSucc 3, Int.ofNat 2,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 2, Int.negSucc 2, Int.negSucc 0, Int.ofNat 2, Int.negSucc 2,
    Int.ofNat 3, Int.negSucc 4, Int.ofNat 4, Int.negSucc 1, Int.negSucc 1, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc4_p9 : List (List Int) := [
  [
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def st_LHA_btenc4_M : List (List Int) := st_LHA_btenc4_p0 ++ st_LHA_btenc4_p1 ++ st_LHA_btenc4_p2 ++ st_LHA_btenc4_p3 ++ st_LHA_btenc4_p4 ++ st_LHA_btenc4_p5 ++ st_LHA_btenc4_p6 ++ st_LHA_btenc4_p7 ++ st_LHA_btenc4_p8 ++ st_LHA_btenc4_p9
def st_LHA_btenc4 : List (List Int) × Nat := (st_LHA_btenc4_M, 1235364027)
theorem cert_LHA_btenc4 :
    bTube2DEq (fStageBTenChunk false false 16 4 raw_sep_bL_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      st_LHA_btenc4 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
