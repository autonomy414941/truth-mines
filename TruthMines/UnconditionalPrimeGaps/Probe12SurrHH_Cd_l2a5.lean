import TruthMines.UnconditionalPrimeGaps.Probe12SurrHH_Cd_l2a4

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_HH_l2a_c5_fst_p0 : List (List Int) := [
  [
    Int.negSucc 946215304935, Int.negSucc 2091279308529, Int.ofNat 3840630724063, Int.ofNat 3196662119489, Int.negSucc 6037061138817, Int.negSucc 354291524085, Int.ofNat 4522127217941, Int.negSucc 1755220880372,
    Int.negSucc 1366962779532, Int.ofNat 1278783870576, Int.negSucc 166856092317, Int.negSucc 230611626678, Int.ofNat 146760749416, Int.negSucc 43374946117, Int.ofNat 7590042624, Int.negSucc 679157364,
    Int.negSucc 49356128, Int.negSucc 57945120, Int.negSucc 53131838, Int.negSucc 17372810, Int.ofNat 23182069, Int.ofNat 47576336, Int.ofNat 42479962, Int.ofNat 11224310,
    Int.negSucc 25434018, Int.negSucc 47448316, Int.negSucc 30037862, Int.ofNat 32133399, Int.ofNat 57997969, Int.negSucc 5005484, Int.negSucc 52461082, Int.negSucc 9319154,
    Int.ofNat 34303930, Int.ofNat 11946925, Int.negSucc 17831082, Int.negSucc 9885642, Int.ofNat 6299956, Int.ofNat 6630584, Int.ofNat 2302692, Int.negSucc 1539944,
    Int.negSucc 9557983, Int.negSucc 9069304, Int.ofNat 11465350, Int.ofNat 19153300, Int.ofNat 76765168, Int.negSucc 430270123, Int.ofNat 1402500782, Int.negSucc 3122264504,
    Int.ofNat 1432550216, Int.ofNat 12310244087, Int.negSucc 36492131898, Int.ofNat 48177905979, Int.negSucc 27162393357, Int.negSucc 10888607811, Int.ofNat 31590560204, Int.negSucc 29279941070
],
  [
    Int.negSucc 12920439237922, Int.ofNat 9730093974398, Int.ofNat 16128806055546, Int.negSucc 18260992474474, Int.negSucc 215699376889, Int.ofNat 11252216427460, Int.negSucc 5604910118432, Int.negSucc 2498419068326,
    Int.ofNat 3307423702877, Int.negSucc 603275125955, Int.negSucc 644200228645, Int.ofNat 405904097962, Int.negSucc 65450913940, Int.negSucc 21826186959, Int.ofNat 13889964962, Int.negSucc 3645107861,
    Int.ofNat 618516921, Int.ofNat 12828858, Int.ofNat 45567033, Int.ofNat 7725516, Int.negSucc 26806376, Int.negSucc 42626973, Int.negSucc 33039802, Int.negSucc 10495688,
    Int.ofNat 17643658, Int.ofNat 50933436, Int.ofNat 37166349, Int.negSucc 43177578, Int.negSucc 65194216, Int.ofNat 18775162, Int.ofNat 58445541, Int.negSucc 1789886,
    Int.negSucc 39118821, Int.negSucc 5362704, Int.ofNat 23158343, Int.ofNat 7670456, Int.negSucc 14152219, Int.negSucc 10126754, Int.ofNat 8908550, Int.ofNat 16484392,
    Int.ofNat 243454, Int.negSucc 26053032, Int.negSucc 23124519, Int.negSucc 19526846, Int.ofNat 352888239, Int.negSucc 1137655128, Int.ofNat 2703448152, Int.negSucc 14643272,
    Int.negSucc 24046855316, Int.ofNat 76187736543, Int.negSucc 108667346496, Int.ofNat 44990598466, Int.ofNat 106714923811, Int.negSucc 224251672642, Int.ofNat 219490145240, Int.negSucc 155349409801
],
  [
    Int.negSucc 14383878433714, Int.ofNat 12150083159942, Int.ofNat 16705443915260, Int.negSucc 22460333224583, Int.ofNat 2590477707997, Int.ofNat 13080079669403, Int.negSucc 8558416863491, Int.negSucc 2041891974880,
    Int.ofNat 4438212281763, Int.negSucc 1293544278057, Int.negSucc 660793818363, Int.ofNat 574203306645, Int.negSucc 144089972518, Int.negSucc 4661229656, Int.ofNat 12373857026, Int.negSucc 3864985767,
    Int.ofNat 731593322, Int.ofNat 40451238, Int.ofNat 76448339, Int.ofNat 17381303, Int.negSucc 40373012, Int.negSucc 69821744, Int.negSucc 57193700, Int.negSucc 18076834,
    Int.ofNat 30836761, Int.ofNat 79896061, Int.ofNat 56712630, Int.negSucc 63215664, Int.negSucc 100504509, Int.ofNat 22786157, Int.ofNat 89847014, Int.ofNat 2932339,
    Int.negSucc 59774254, Int.negSucc 11950375, Int.ofNat 34637524, Int.ofNat 13326848, Int.negSucc 19760065, Int.negSucc 14597135, Int.ofNat 10463307, Int.ofNat 20043446,
    Int.ofNat 2994184, Int.negSucc 27396359, Int.negSucc 30658690, Int.negSucc 29380557, Int.ofNat 383773937, Int.negSucc 1172219451, Int.ofNat 2649226056, Int.ofNat 1098793908,
    Int.negSucc 28536131364, Int.ofNat 84389461904, Int.negSucc 113594550748, Int.ofNat 35199816981, Int.ofNat 134093619978, Int.negSucc 257466509663, Int.ofNat 244504798301, Int.negSucc 170572052068
],
  [
    Int.negSucc 2871059051054, Int.negSucc 2275310033634, Int.ofNat 7792906407567, Int.ofNat 3117804918630, Int.negSucc 9577332955952, Int.ofNat 635508396869, Int.ofNat 6560980875123, Int.negSucc 3043471208486,
    Int.negSucc 1811774919562, Int.ofNat 1959703371379, Int.negSucc 332558416761, Int.negSucc 321818976498, Int.ofNat 225308481145, Int.negSucc 70966552203, Int.ofNat 13488908586, Int.negSucc 1462109030,
    Int.negSucc 12063088, Int.negSucc 90137732, Int.negSucc 79251143, Int.negSucc 26918175, Int.ofNat 33514681, Int.ofNat 70559247, Int.ofNat 63785968, Int.ofNat 16992098,
    Int.negSucc 38151501, Int.negSucc 69684995, Int.negSucc 43653049, Int.ofNat 45885510, Int.ofNat 84581461, Int.negSucc 5421406, Int.negSucc 76418292, Int.negSucc 15301288,
    Int.ofNat 49876076, Int.ofNat 18413026, Int.negSucc 25740724, Int.negSucc 14603507, Int.ofNat 8739384, Int.ofNat 9021404, Int.ofNat 3924136, Int.negSucc 456867,
    Int.negSucc 14012689, Int.negSucc 16617285, Int.ofNat 14560146, Int.ofNat 27138210, Int.ofNat 152844295, Int.negSucc 768111083, Int.ofNat 2401246619, Int.negSucc 4732246896,
    Int.negSucc 294867673, Int.ofNat 26462404433, Int.negSucc 66422940331, Int.ofNat 77581397740, Int.negSucc 30159634585, Int.negSucc 39580500391, Int.ofNat 70500677019, Int.negSucc 60446273159
],
  [
    Int.negSucc 7644713965230, Int.ofNat 3554519201860, Int.ofNat 11632230582681, Int.negSucc 7243022294452, Int.negSucc 4857806218601, Int.ofNat 5732297943990, Int.ofNat 558569889022, Int.negSucc 2713599788653,
    Int.ofNat 692953569543, Int.ofNat 682356413557, Int.negSucc 475236137413, Int.ofNat 35681328567, Int.ofNat 80320871458, Int.negSucc 45731657180, Int.ofNat 13381565433, Int.negSucc 2480058205,
    Int.ofNat 292475810, Int.negSucc 37798264, Int.negSucc 16952257, Int.negSucc 9766771, Int.ofNat 3116212, Int.ofNat 13760986, Int.ofNat 15360621, Int.ofNat 3701031,
    Int.negSucc 9759329, Int.negSucc 9599336, Int.negSucc 3725297, Int.ofNat 1306797, Int.ofNat 9813692, Int.ofNat 6819242, Int.negSucc 8873462, Int.negSucc 8689909,
    Int.ofNat 5315293, Int.ofNat 6635795, Int.negSucc 1457818, Int.negSucc 3549381, Int.negSucc 2244746, Int.negSucc 368874, Int.ofNat 5694793, Int.ofNat 7429900,
    Int.negSucc 6160385, Int.negSucc 19967359, Int.negSucc 4295903, Int.ofNat 3256608, Int.ofNat 239298596, Int.negSucc 900467162, Int.ofNat 2409476087, Int.negSucc 2220489995,
    Int.negSucc 11576651340, Int.ofNat 48619453871, Int.negSucc 82765649848, Int.ofNat 57704720687, Int.ofNat 36631085779, Int.negSucc 125157006497, Int.ofNat 137352809641, Int.negSucc 102138600486
],
  [
    Int.negSucc 14211994514884, Int.ofNat 13194922104661, Int.ofNat 15377082808954, Int.negSucc 24116284831833, Int.ofNat 5115081087933, Int.ofNat 13423915133558, Int.negSucc 10549654067256, Int.negSucc 1350215933024,
    Int.ofNat 5068163316231, Int.negSucc 1839580284693, Int.negSucc 602110007563, Int.ofNat 677838114165, Int.negSucc 206692286764, Int.ofNat 13125450258, Int.ofNat 9436404000, Int.negSucc 3643606371,
    Int.ofNat 763328045, Int.ofNat 65185876, Int.ofNat 99521704, Int.ofNat 24563261, Int.negSucc 50886035, Int.negSucc 90730059, Int.negSucc 75529698, Int.negSucc 22627704,
    Int.ofNat 42051533, Int.ofNat 100684760, Int.ofNat 69884079, Int.negSucc 77816808, Int.negSucc 126237287, Int.ofNat 25696073, Int.ofNat 113259723, Int.ofNat 6462692,
    Int.negSucc 75097587, Int.negSucc 16973306, Int.ofNat 42536816, Int.ofNat 17802227, Int.negSucc 22382200, Int.negSucc 17899894, Int.ofNat 9015614, Int.ofNat 21154738,
    Int.ofNat 8025146, Int.negSucc 23533372, Int.negSucc 36896955, Int.negSucc 38785266, Int.ofNat 351743642, Int.negSucc 979384763, Int.ofNat 2007810112, Int.ofNat 2604735193,
    Int.negSucc 29546909009, Int.ofNat 79463470880, Int.negSucc 97427794700, Int.ofNat 12533337247, Int.ofNat 148662008727, Int.negSucc 255274002184, Int.ofNat 232299295096, Int.negSucc 158648372222
],
  [
    Int.negSucc 2645616188087, Int.negSucc 304808340213, Int.ofNat 5481302002020, Int.negSucc 24412045287, Int.negSucc 4977027360268, Int.ofNat 1338265501348, Int.ofNat 2893439211082, Int.negSucc 1799350530246,
    Int.negSucc 641296335902, Int.ofNat 960293582839, Int.negSucc 229875196198, Int.negSucc 130209644950, Int.ofNat 110771297904, Int.negSucc 38695805928, Int.ofNat 8229564489, Int.negSucc 1084000235,
    Int.ofNat 48771952, Int.negSucc 46240357, Int.negSucc 37616150, Int.negSucc 13540863, Int.ofNat 15212547, Int.ofNat 33393021, Int.ofNat 30774536, Int.ofNat 8062257,
    Int.negSucc 18732009, Int.negSucc 32212543, Int.negSucc 19467863, Int.ofNat 20140233, Int.ofNat 38549320, Int.negSucc 823345, Int.negSucc 34898819, Int.negSucc 8452183,
    Int.ofNat 22705705, Int.ofNat 9085139, Int.negSucc 11465433, Int.negSucc 6435019, Int.ofNat 3454425, Int.ofNat 2939063, Int.ofNat 2313134, Int.ofNat 2103397,
    Int.negSucc 6085159, Int.negSucc 11155585, Int.ofNat 3816259, Int.ofNat 11330220, Int.ofNat 108134613, Int.negSucc 475004560, Int.ofNat 1400550661, Int.negSucc 2235233110,
    Int.negSucc 2536093978, Int.ofNat 20083191825, Int.negSucc 42158172595, Int.ofNat 41024881866, Int.negSucc 3450373533, Int.negSucc 41267669918, Int.ofNat 55477171787, Int.negSucc 44385150251
],
  [
    Int.negSucc 1031451635587, Int.negSucc 2733855935318, Int.ofNat 4617559862438, Int.ofNat 4218959470070, Int.negSucc 7556671873061, Int.negSucc 576618225622, Int.ofNat 5728698330694, Int.negSucc 2168516144611,
    Int.negSucc 1750580037215, Int.ofNat 1608386705401, Int.negSucc 201392081051, Int.negSucc 293514908770, Int.ofNat 184521320236, Int.negSucc 54050343760, Int.ofNat 9338604869, Int.negSucc 805933899,
    Int.negSucc 67212536, Int.negSucc 70914543, Int.negSucc 66309808, Int.negSucc 22623227, Int.ofNat 27537800, Int.ofNat 58326463, Int.ofNat 53058256, Int.ofNat 15521480,
    Int.negSucc 30357558, Int.negSucc 59218609, Int.negSucc 38114035, Int.ofNat 38693353, Int.ofNat 71400753, Int.negSucc 4513542, Int.negSucc 63880392, Int.negSucc 12884630,
    Int.ofNat 41776115, Int.ofNat 15330634, Int.negSucc 22266970, Int.negSucc 11934820, Int.ofNat 9082617, Int.ofNat 7557435, Int.ofNat 306362, Int.negSucc 2077432,
    Int.negSucc 8293386, Int.negSucc 8464802, Int.ofNat 11356652, Int.ofNat 20278399, Int.ofNat 66631076, Int.negSucc 398345626, Int.ofNat 1335708944, Int.negSucc 3189973146,
    Int.ofNat 2316089138, Int.ofNat 9877597333, Int.negSucc 33424159838, Int.ofNat 47596054377, Int.negSucc 31455961722, Int.negSucc 3332564568, Int.ofNat 24745484006, Int.negSucc 24707887052
]
]

private def cd_HH_l2a_c5_fst_p1 : List (List Int) := [
  [
    Int.negSucc 9943526131430, Int.ofNat 10169847980388, Int.ofNat 9869132547476, Int.negSucc 18389855629566, Int.ofNat 5592822528674, Int.ofNat 9786496808074, Int.negSucc 9031076240554, Int.negSucc 418955458734,
    Int.ofNat 4084343971914, Int.negSucc 1729580131642, Int.negSucc 381285939575, Int.ofNat 561357802041, Int.negSucc 195314567481, Int.ofNat 23157724344, Int.ofNat 4403671790, Int.negSucc 2410770092,
    Int.ofNat 566669414, Int.ofNat 66135616, Int.ofNat 88813755, Int.ofNat 22728983, Int.negSucc 44924819, Int.negSucc 81253677, Int.negSucc 68027868, Int.negSucc 19102796,
    Int.ofNat 39169032, Int.ofNat 87873485, Int.ofNat 59788126, Int.negSucc 67293587, Int.negSucc 110275289, Int.ofNat 21201380, Int.ofNat 99450389, Int.ofNat 6885027,
    Int.negSucc 65778746, Int.negSucc 15835184, Int.ofNat 36435273, Int.ofNat 16299461, Int.negSucc 17541469, Int.negSucc 15573542, Int.ofNat 4372324, Int.ofNat 15878051,
    Int.ofNat 10935077, Int.negSucc 12741843, Int.negSucc 32198653, Int.negSucc 36246666, Int.ofNat 215313392, Int.negSucc 498424046, Int.ofNat 783901625, Int.ofNat 3279248607,
    Int.negSucc 21650990156, Int.ofNat 50832933747, Int.negSucc 52525141782, Int.negSucc 13167235088, Int.ofNat 118128594293, Int.negSucc 176528311856, Int.ofNat 150792781875, Int.negSucc 99548087892
],
  [
    Int.negSucc 928607719469, Int.ofNat 1415566675318, Int.ofNat 479580891230, Int.negSucc 2470449911576, Int.ofNat 1523232659917, Int.ofNat 1108986171583, Int.negSucc 1663094741606, Int.ofNat 222794822738,
    Int.ofNat 648475599862, Int.negSucc 381449792432, Int.negSucc 15557388363, Int.ofNat 95612498352, Int.negSucc 43405162889, Int.ofNat 9104050635, Int.negSucc 680033014, Int.negSucc 156597830,
    Int.ofNat 67832577, Int.ofNat 14618994, Int.ofNat 16339629, Int.ofNat 4404075, Int.negSucc 7993395, Int.negSucc 14746272, Int.negSucc 12369535, Int.negSucc 3212478,
    Int.ofNat 7090356, Int.ofNat 15314103, Int.ofNat 10594471, Int.negSucc 11808449, Int.negSucc 19648060, Int.ofNat 3855373, Int.ofNat 17747870, Int.ofNat 1277257,
    Int.negSucc 11655829, Int.negSucc 3427132, Int.ofNat 6226286, Int.ofNat 4218371, Int.negSucc 2339797, Int.negSucc 4474583, Int.negSucc 1185619, Int.ofNat 3733751,
    Int.ofNat 5359396, Int.negSucc 194075, Int.negSucc 8938795, Int.negSucc 9201891, Int.ofNat 3638576, Int.ofNat 74971988, Int.negSucc 342094670, Int.ofNat 1344470996,
    Int.negSucc 2998617152, Int.ofNat 2232917514, Int.ofNat 5029559284, Int.negSucc 16487600615, Int.ofNat 22598938581, Int.negSucc 18016745161, Int.ofNat 8817942666, Int.negSucc 3567913443
],
  [
    Int.ofNat 7085385659437, Int.negSucc 8741740576991, Int.negSucc 5614190306601, Int.ofNat 15521512461501, Int.negSucc 7196211603614, Int.negSucc 7601534258110, Int.ofNat 9065557749858, Int.negSucc 540165490228,
    Int.negSucc 3768296883563, Int.ofNat 1937950838148, Int.ofNat 207792765316, Int.negSucc 538794856452, Int.ofNat 219979493654, Int.negSucc 38778440271, Int.ofNat 367532867, Int.ofNat 1499894913,
    Int.negSucc 451762248, Int.negSucc 76564233, Int.negSucc 93047076, Int.negSucc 27413237, Int.ofNat 42835846, Int.ofNat 82988372, Int.ofNat 72498592, Int.ofNat 22455519,
    Int.negSucc 40138142, Int.negSucc 89532150, Int.negSucc 60438910, Int.ofNat 63777938, Int.ofNat 109613063, Int.negSucc 14915919, Int.negSucc 97820674, Int.negSucc 12292994,
    Int.ofNat 64543270, Int.ofNat 18408657, Int.negSucc 36115412, Int.negSucc 15754403, Int.ofNat 18336454, Int.ofNat 12561280, Int.negSucc 6915422, Int.negSucc 11590719,
    Int.negSucc 5447476, Int.ofNat 9171707, Int.ofNat 22519192, Int.ofNat 29168238, Int.negSucc 170759934, Int.ofNat 408035633, Int.negSucc 656449764, Int.negSucc 2554693454,
    Int.ofNat 17223545490, Int.negSucc 40734412089, Int.ofNat 42586020464, Int.ofNat 9423058401, Int.negSucc 93280793252, Int.ofNat 140290044934, Int.negSucc 119905557500, Int.ofNat 78889039939
],
  [
    Int.negSucc 1415489897207, Int.ofNat 3223035043641, Int.negSucc 278851914670, Int.negSucc 5488755107426, Int.ofNat 4608281078253, Int.ofNat 2139653924319, Int.negSucc 4408609602896, Int.ofNat 935407486341,
    Int.ofNat 1600480724762, Int.negSucc 1083779149519, Int.ofNat 21389190003, Int.ofNat 244788871754, Int.negSucc 123772883324, Int.ofNat 29747576363, Int.negSucc 3534631307, Int.negSucc 80833974,
    Int.ofNat 142666586, Int.ofNat 48540172, Int.ofNat 49065383, Int.ofNat 13608445, Int.negSucc 24313865, Int.negSucc 45473104, Int.negSucc 38500049, Int.negSucc 8706395,
    Int.ofNat 24282278, Int.ofNat 45617294, Int.ofNat 29119781, Int.negSucc 34210546, Int.negSucc 57550991, Int.ofNat 9419647, Int.ofNat 52784185, Int.ofNat 5264489,
    Int.negSucc 34665566, Int.negSucc 9702194, Int.ofNat 17869647, Int.ofNat 9678550, Int.negSucc 5902074, Int.negSucc 8123137, Int.negSucc 3418041, Int.ofNat 4308115,
    Int.ofNat 12188624, Int.ofNat 5625728, Int.negSucc 17167986, Int.negSucc 23004396, Int.negSucc 31474422, Int.ofNat 301992401, Int.negSucc 1122843207, Int.ofNat 3334176653,
    Int.negSucc 4898346803, Int.negSucc 2486745544, Int.ofNat 23801747772, Int.negSucc 45257004347, Int.ofNat 44122484747, Int.negSucc 20040488035, Int.negSucc 2606948044, Int.ofNat 9043035801
],
  [
    Int.ofNat 2963223585300, Int.ofNat 1579760165443, Int.negSucc 7314345121627, Int.negSucc 1974789827252, Int.ofNat 8234882678017, Int.negSucc 979748821072, Int.negSucc 5419702442380, Int.ofNat 2710993787173,
    Int.ofNat 1428482734118, Int.negSucc 1660111046832, Int.ofNat 310616647957, Int.ofNat 260713476825, Int.negSucc 190981974885, Int.ofNat 61793683581, Int.negSucc 12119136799, Int.ofNat 1396599051,
    Int.negSucc 13877019, Int.ofNat 75709480, Int.ofNat 64728197, Int.ofNat 21564790, Int.negSucc 27882863, Int.negSucc 57837071, Int.negSucc 51693250, Int.negSucc 12915194,
    Int.ofNat 31303103, Int.ofNat 56237545, Int.ofNat 35438324, Int.negSucc 38023150, Int.negSucc 69358812, Int.ofNat 5790061, Int.ofNat 62949302, Int.ofNat 11516966,
    Int.negSucc 41007074, Int.negSucc 15354225, Int.ofNat 20752850, Int.ofNat 13780489, Int.negSucc 5866746, Int.negSucc 10175463, Int.negSucc 6452612, Int.ofNat 2275320,
    Int.ofNat 17193800, Int.ofNat 15945623, Int.negSucc 18027415, Int.negSucc 27331195, Int.negSucc 165236539, Int.ofNat 838750828, Int.negSucc 2607772240, Int.ofNat 5051220951,
    Int.ofNat 643590172, Int.negSucc 29293646281, Int.ofNat 72470060929, Int.negSucc 83678450021, Int.ofNat 31208827942, Int.ofNat 44557995826, Int.negSucc 77190402731, Int.ofNat 65417495554
],
  [
    Int.ofNat 15399650690841, Int.negSucc 13346172857976, Int.negSucc 17564692310941, Int.ofNat 24593295198724, Int.negSucc 3499002450939, Int.negSucc 14146397603751, Int.ofNat 9757410071616, Int.ofNat 1997028058582,
    Int.negSucc 4945881554108, Int.ofNat 1544315703721, Int.ofNat 693146474689, Int.negSucc 646188990688, Int.ofNat 172548065699, Int.negSucc 46311805, Int.negSucc 12454243580, Int.ofNat 4089138820,
    Int.negSucc 794278071, Int.negSucc 50753204, Int.negSucc 89738680, Int.negSucc 22182222, Int.ofNat 45420356, Int.ofNat 81148214, Int.ofNat 68027506, Int.ofNat 22450974,
    Int.negSucc 36243950, Int.negSucc 92835700, Int.negSucc 65238494, Int.ofNat 70874587, Int.ofNat 115053895, Int.negSucc 22752193, Int.negSucc 102414601, Int.negSucc 6222288,
    Int.ofNat 68105268, Int.ofNat 14627708, Int.negSucc 39710086, Int.negSucc 13975272, Int.ofNat 23407229, Int.ofNat 13710635, Int.negSucc 14384895, Int.negSucc 19573034,
    Int.ofNat 1625010, Int.ofNat 30086547, Int.ofNat 27500232, Int.ofNat 28192738, Int.negSucc 432660062, Int.ofNat 1382074683, Int.negSucc 3231923488, Int.negSucc 403555264,
    Int.ofNat 30563907747, Int.negSucc 94564499374, Int.ofNat 132384858032, Int.negSucc 50528266026, Int.negSucc 138031338711, Int.ofNat 281061295298, Int.negSucc 271939076111, Int.ofNat 191075112659
],
  [
    Int.ofNat 9371553855446, Int.negSucc 5854255812592, Int.negSucc 12839640523176, Int.ofNat 11299251909427, Int.ofNat 2739623333088, Int.negSucc 7654952846532, Int.ofNat 1948983179902, Int.ofNat 2485912830213,
    Int.negSucc 1708026942483, Int.negSucc 129963338350, Int.ofNat 518381009644, Int.negSucc 182608365875, Int.negSucc 17584213835, Int.ofNat 33757609450, Int.negSucc 12895226419, Int.ofNat 2823100642,
    Int.negSucc 404232230, Int.ofNat 19484570, Int.negSucc 7323722, Int.ofNat 573505, Int.ofNat 5109325, Int.ofNat 5722868, Int.ofNat 3659747, Int.ofNat 5093608,
    Int.ofNat 2007950, Int.negSucc 13410080, Int.negSucc 13019658, Int.ofNat 12145441, Int.ofNat 16437344, Int.negSucc 7014201, Int.negSucc 13136472, Int.ofNat 2824238,
    Int.ofNat 9204418, Int.negSucc 801812, Int.negSucc 7759616, Int.negSucc 43640, Int.ofNat 9124014, Int.ofNat 2504511, Int.negSucc 12000254, Int.negSucc 10704825,
    Int.ofNat 11112293, Int.ofNat 27032139, Int.ofNat 4747469, Int.negSucc 2357989, Int.negSucc 327318784, Int.ofNat 1222139752, Int.negSucc 3236658029, Int.ofNat 2754483821,
    Int.ofNat 16540635340, Int.negSucc 67214485846, Int.ofNat 112529632269, Int.negSucc 75714658037, Int.negSucc 54964090434, Int.ofNat 175262876198, Int.negSucc 189755729952, Int.ofNat 140150729047
],
  [
    Int.ofNat 7200624292693, Int.ofNat 442241383083, Int.negSucc 14551670425932, Int.ofNat 693274995921, Int.ofNat 12715402735424, Int.negSucc 3806694078901, Int.negSucc 7194093283308, Int.ofNat 4681591148303,
    Int.ofNat 1522486776857, Int.negSucc 2431150838120, Int.ofNat 609467228780, Int.ofNat 318295021404, Int.negSucc 280522661865, Int.ofNat 99548998994, Int.negSucc 21488685847, Int.ofNat 2894226500,
    Int.negSucc 146710137, Int.ofNat 115439755, Int.ofNat 91703655, Int.ofNat 32181738, Int.negSucc 38048535, Int.negSucc 81767526, Int.negSucc 74278059, Int.negSucc 18095607,
    Int.ofNat 45784405, Int.ofNat 77604191, Int.ofNat 47350394, Int.negSucc 50301551, Int.negSucc 94736615, Int.ofNat 4546886, Int.ofNat 86212656, Int.ofNat 18790988,
    Int.negSucc 55981400, Int.negSucc 22588221, Int.ofNat 27659210, Int.ofNat 18771072, Int.negSucc 6499947, Int.negSucc 11949804, Int.negSucc 10799080, Int.negSucc 1618572,
    Int.ofNat 24225927, Int.ofNat 30408459, Int.negSucc 19798866, Int.negSucc 36262514, Int.negSucc 322044457, Int.ofNat 1478176417, Int.negSucc 4408327401, Int.ofNat 7366320996,
    Int.ofNat 6374766234, Int.negSucc 59921777515, Int.ofNat 130157739977, Int.negSucc 132005799047, Int.ofNat 21104696251, Int.ofNat 116054291581, Int.negSucc 162697035239, Int.ofNat 131115563445
]
]

private def cd_HH_l2a_c5_fst_p2 : List (List Int) := [
  [
    Int.ofNat 19952892039959, Int.negSucc 14344048423974, Int.negSucc 25554642552398, Int.ofNat 27097554923128, Int.ofNat 1798198352144, Int.negSucc 17090638951074, Int.ofNat 7455626310922, Int.ofNat 4241280797321,
    Int.negSucc 4716436502024, Int.ofNat 609726860671, Int.ofNat 1024071388294, Int.negSucc 563557790247, Int.ofNat 64220445779, Int.ofNat 43868345918, Int.negSucc 23047927245, Int.ofNat 5730333548,
    Int.negSucc 931751728, Int.negSucc 5885231, Int.negSucc 57807569, Int.negSucc 9071295, Int.ofNat 34408724, Int.ofNat 53825691, Int.ofNat 41593051, Int.ofNat 15046240,
    Int.negSucc 20778166, Int.negSucc 67429280, Int.negSucc 50039503, Int.ofNat 56982983, Int.ofNat 85313043, Int.negSucc 24878805, Int.negSucc 75826164, Int.ofNat 2894835,
    Int.ofNat 50994026, Int.ofNat 5646848, Int.negSucc 31310488, Int.negSucc 7643828, Int.ofNat 21524693, Int.ofNat 10842612, Int.negSucc 17756543, Int.negSucc 22406802,
    Int.ofNat 8331103, Int.ofNat 43677451, Int.ofNat 25132612, Int.ofNat 19032978, Int.negSucc 586985367, Int.ofNat 2020914042, Int.negSucc 5043402852, Int.ofNat 2006176603,
    Int.ofNat 35954791084, Int.negSucc 124627488234, Int.ofNat 189862649038, Int.negSucc 99833534362, Int.negSucc 145870413235, Int.ofNat 349951331991, Int.negSucc 355488736708, Int.ofNat 255519486699
],
  [
    Int.ofNat 16453163691411, Int.negSucc 12673529350452, Int.negSucc 20269925973763, Int.ofNat 23711300839864, Int.negSucc 334107344551, Int.negSucc 14446596252946, Int.ofNat 7635750082883, Int.ofNat 3021622119152,
    Int.negSucc 4373702586539, Int.ofNat 902011934679, Int.ofNat 807967969845, Int.negSucc 543061047319, Int.ofNat 98620502227, Int.ofNat 23575162068, Int.negSucc 17024313516, Int.ofNat 4602460654,
    Int.negSucc 793114146, Int.negSucc 18298656, Int.negSucc 61791927, Int.negSucc 12963069, Int.ofNat 32974003, Int.ofNat 55523539, Int.ofNat 45099876, Int.ofNat 17050952,
    Int.negSucc 21475149, Int.negSucc 67995709, Int.negSucc 50619641, Int.ofNat 54371259, Int.ofNat 85061517, Int.negSucc 20906749, Int.negSucc 74890463, Int.negSucc 806164,
    Int.ofNat 50104394, Int.ofNat 8652282, Int.negSucc 30663128, Int.negSucc 10080505, Int.ofNat 20625664, Int.ofNat 12516442, Int.negSucc 15637842, Int.negSucc 21765738,
    Int.ofNat 5102682, Int.ofNat 37628720, Int.ofNat 25522864, Int.ofNat 19939151, Int.negSucc 491699975, Int.ofNat 1643987272, Int.negSucc 4019231118, Int.ofNat 957125109,
    Int.ofNat 31560013877, Int.negSucc 105053185491, Int.ofNat 155531565142, Int.negSucc 74344705283, Int.negSucc 133748920875, Int.ofNat 301454350576, Int.negSucc 301221211838, Int.ofNat 215132576767
],
  [
    Int.ofNat 6844975270872, Int.ofNat 436746628970, Int.negSucc 13848243139352, Int.ofNat 632421333661, Int.ofNat 12122002006387, Int.negSucc 3611201358398, Int.negSucc 6867355259087, Int.ofNat 4458937359092,
    Int.ofNat 1456921024693, Int.negSucc 2318676238239, Int.ofNat 579924105745, Int.ofNat 304144748896, Int.negSucc 267562152219, Int.ofNat 94875109241, Int.negSucc 20466317756, Int.ofNat 2753473929,
    Int.negSucc 138415106, Int.ofNat 111081749, Int.ofNat 88635786, Int.ofNat 31443221, Int.negSucc 36428714, Int.negSucc 78960668, Int.negSucc 72132599, Int.negSucc 17967881,
    Int.ofNat 44384963, Int.ofNat 75250951, Int.ofNat 45608866, Int.negSucc 48066752, Int.negSucc 91156835, Int.ofNat 3348579, Int.ofNat 82848188, Int.ofNat 18901206,
    Int.negSucc 53828353, Int.negSucc 21678801, Int.ofNat 26750721, Int.ofNat 16949546, Int.negSucc 6833145, Int.negSucc 9634316, Int.negSucc 8734583, Int.negSucc 3182631,
    Int.ofNat 20070515, Int.ofNat 28788159, Int.negSucc 15015837, Int.negSucc 31865586, Int.negSucc 295732791, Int.ofNat 1331662124, Int.negSucc 3948325387, Int.ofNat 6447318635,
    Int.ofNat 6421308531, Int.negSucc 55106730412, Int.ofNat 117667207557, Int.negSucc 116957095325, Int.ofNat 14459775707, Int.ofNat 109850803486, Int.negSucc 150673727921, Int.ofNat 120878401315
],
  [
    Int.ofNat 13636132223221, Int.negSucc 8061555994637, Int.negSucc 19116371721227, Int.ofNat 15703111785614, Int.ofNat 4969060008305, Int.negSucc 10948751364041, Int.ofNat 2031568600255, Int.ofNat 3875640052785,
    Int.negSucc 2224099691180, Int.negSucc 405083984273, Int.ofNat 774338420994, Int.negSucc 223506480281, Int.negSucc 50225288193, Int.ofNat 55927598115, Int.negSucc 19833576999, Int.ofNat 4171026020,
    Int.negSucc 580048075, Int.ofNat 30559622, Int.negSucc 5371849, Int.ofNat 5648776, Int.ofNat 9785658, Int.ofNat 7237063, Int.ofNat 1250954, Int.ofNat 1536070,
    Int.ofNat 544037, Int.negSucc 15280051, Int.negSucc 13840665, Int.ofNat 19155241, Int.ofNat 21480418, Int.negSucc 14951698, Int.negSucc 19245935, Int.ofNat 8834421,
    Int.ofNat 13518041, Int.negSucc 4106443, Int.negSucc 9662652, Int.ofNat 840862, Int.ofNat 9172366, Int.ofNat 3488107, Int.negSucc 10807171, Int.negSucc 13430026,
    Int.ofNat 8237847, Int.ofNat 31643190, Int.ofNat 11870530, Int.ofNat 3933048, Int.negSucc 408006692, Int.ofNat 1475307410, Int.negSucc 3826137761, Int.ofNat 2641729395,
    Int.ofNat 22291290239, Int.negSucc 84807846226, Int.ofNat 136941139694, Int.negSucc 84655458894, Int.negSucc 81139071561, Int.ofNat 227864427139, Int.negSucc 240484707388, Int.ofNat 175788906215
],
  [
    Int.ofNat 13856147921043, Int.negSucc 12892632815472, Int.negSucc 14965338178517, Int.ofNat 23557808880448, Int.negSucc 5047527616978, Int.negSucc 13099368155371, Int.ofNat 10335001775806, Int.ofNat 1300417488454,
    Int.negSucc 4957288480511, Int.ofNat 1806820807856, Int.ofNat 585778661409, Int.negSucc 663453313071, Int.ofNat 203030820438, Int.negSucc 13215651856, Int.negSucc 9134448340, Int.ofNat 3548360482,
    Int.negSucc 744742271, Int.negSucc 63599952, Int.negSucc 97166144, Int.negSucc 24032050, Int.ofNat 49567532, Int.ofNat 88446599, Int.ofNat 73656855, Int.ofNat 22182132,
    Int.negSucc 40819008, Int.negSucc 98227587, Int.negSucc 68357481, Int.ofNat 75909018, Int.ofNat 123207372, Int.negSucc 25111654, Int.negSucc 110467945, Int.negSucc 6297018,
    Int.ofNat 73238277, Int.ofNat 16679358, Int.negSucc 41521754, Int.negSucc 17651910, Int.ofNat 21873569, Int.ofNat 17896695, Int.negSucc 8701618, Int.negSucc 21113137,
    Int.negSucc 8230185, Int.ofNat 23205509, Int.ofNat 36718252, Int.ofNat 38211333, Int.negSucc 343119671, Int.ofNat 948713086, Int.negSucc 1932169079, Int.negSucc 2626844484,
    Int.ofNat 28980826343, Int.negSucc 77551593607, Int.ofNat 94557336110, Int.negSucc 11081377028, Int.negSucc 146365288823, Int.ofNat 249933511912, Int.negSucc 226967376733, Int.ofNat 154889574594
],
  [
    Int.negSucc 5294904890662, Int.ofNat 6003559244592, Int.ofNat 4697868552743, Int.negSucc 10743966329492, Int.ofNat 4240186948206, Int.ofNat 5459708669855, Int.negSucc 5843316736110, Int.ofNat 105464588945,
    Int.ofNat 2512962532750, Int.negSucc 1198268069271, Int.negSucc 178221477220, Int.ofNat 353640463145, Int.negSucc 135818383815, Int.ofNat 21093130424, Int.ofNat 965073983, Int.negSucc 1197208302,
    Int.ofNat 323191465, Int.ofNat 50011106, Int.ofNat 61443481, Int.ofNat 16923756, Int.negSucc 30052228, Int.negSucc 56214150, Int.negSucc 48095556, Int.negSucc 13451606,
    Int.ofNat 28344343, Int.ofNat 59935134, Int.ofNat 39414749, Int.negSucc 44057952, Int.negSucc 73924390, Int.ofNat 11528118, Int.ofNat 66772544, Int.ofNat 6913618,
    Int.negSucc 44125490, Int.negSucc 11150038, Int.ofNat 24235336, Int.ofNat 9349169, Int.negSucc 11605966, Int.negSucc 6978100, Int.ofNat 3854111, Int.ofNat 6068475,
    Int.ofNat 3749857, Int.negSucc 4636936, Int.negSucc 14121853, Int.negSucc 20148725, Int.ofNat 114035581, Int.negSucc 282320382, Int.ofNat 471843462, Int.ofNat 1631776900,
    Int.negSucc 11431161054, Int.ofNat 27382660017, Int.negSucc 29194281849, Int.negSucc 5056552329, Int.ofNat 61199082707, Int.negSucc 93187665845, Int.ofNat 79949111643, Int.negSucc 52536877609
],
  [
    Int.negSucc 894765957945, Int.ofNat 2979134100087, Int.negSucc 1070207007678, Int.negSucc 4991986516156, Int.ofNat 4937148957162, Int.ofNat 1746374219447, Int.negSucc 4444333821970, Int.ofNat 1121436469833,
    Int.ofNat 1551414311983, Int.negSucc 1129869254310, Int.ofNat 54207407798, Int.ofNat 242005746272, Int.negSucc 129104487118, Int.ofNat 32839512665, Int.negSucc 4442172714, Int.ofNat 83243822,
    Int.ofNat 114870206, Int.ofNat 43603679, Int.ofNat 46762001, Int.ofNat 17076310, Int.negSucc 17302281, Int.negSucc 39090718, Int.negSucc 36975562, Int.negSucc 14020714,
    Int.ofNat 17931910, Int.ofNat 42644490, Int.ofNat 29453049, Int.negSucc 26117546, Int.negSucc 50007575, Int.ofNat 1487125, Int.ofNat 43229679, Int.ofNat 10392774,
    Int.negSucc 28352651, Int.negSucc 11320748, Int.ofNat 16504298, Int.ofNat 8153804, Int.negSucc 9589719, Int.negSucc 5324679, Int.ofNat 5423566, Int.ofNat 4238673,
    Int.negSucc 858446, Int.negSucc 3202666, Int.negSucc 5333090, Int.negSucc 8621537, Int.ofNat 48634856, Int.negSucc 112103458, Int.ofNat 161041244, Int.ofNat 844554989,
    Int.negSucc 5191250320, Int.ofNat 11875988289, Int.negSucc 11805609070, Int.negSucc 4071132809, Int.ofNat 28625110889, Int.negSucc 41665734350, Int.ofNat 34947867196, Int.negSucc 22679967436
],
  [
    Int.negSucc 5592439198264, Int.negSucc 1317137675647, Int.ofNat 12225338396523, Int.ofNat 1035951493461, Int.negSucc 11966774641601, Int.ofNat 2547642905535, Int.ofNat 7300386479241, Int.negSucc 4182327457118,
    Int.negSucc 1741126892383, Int.ofNat 2347661181899, Int.negSucc 514990077616, Int.negSucc 337582784063, Int.ofNat 270492773480, Int.negSucc 91823610465, Int.ofNat 18971904952, Int.negSucc 2390301387,
    Int.ofNat 82246215, Int.negSucc 108970680, Int.negSucc 90293290, Int.negSucc 31619456, Int.ofNat 37211950, Int.ofNat 80005320, Int.ofNat 72868671, Int.ofNat 18950175,
    Int.negSucc 43783479, Int.negSucc 77478764, Int.negSucc 48154761, Int.ofNat 50114136, Int.ofNat 94145520, Int.negSucc 4669946, Int.negSucc 85146768, Int.negSucc 18429966,
    Int.ofNat 55389489, Int.ofNat 21998619, Int.negSucc 28038022, Int.negSucc 17972887, Int.ofNat 8148236, Int.ofNat 11480622, Int.ofNat 7636713, Int.ofNat 191519,
    Int.negSucc 20231606, Int.negSucc 24599993, Int.ofNat 18347271, Int.ofNat 33226784, Int.ofNat 253828092, Int.negSucc 1200260949, Int.ofNat 3634700038, Int.negSucc 6430247001,
    Int.negSucc 3670859400, Int.ofNat 46312188264, Int.negSucc 105065755527, Int.ofNat 111678566597, Int.negSucc 26778119291, Int.negSucc 83759025790, Int.ofNat 124916426067, Int.negSucc 102430455817
]
]

private def cd_HH_l2a_c5_fst_p3 : List (List Int) := [
  [
    Int.negSucc 9141082797185, Int.ofNat 5370395509381, Int.ofNat 12846650209652, Int.negSucc 10472080348377, Int.negSucc 3403058047386, Int.ofNat 7324988161421, Int.negSucc 1302782460582, Int.negSucc 2616481471692,
    Int.ofNat 1471420617317, Int.ofNat 287349152957, Int.negSucc 520401547732, Int.ofNat 146658033995, Int.ofNat 35502214130, Int.negSucc 37992850462, Int.ofNat 13373729817, Int.negSucc 2803808578,
    Int.ofNat 384000307, Int.negSucc 24103643, Int.ofNat 2398427, Int.negSucc 1559594, Int.negSucc 2429285, Int.negSucc 1357450, Int.negSucc 414001, Int.negSucc 4508481,
    Int.negSucc 3687227, Int.ofNat 9068449, Int.ofNat 9426608, Int.negSucc 7982074, Int.negSucc 10030708, Int.ofNat 4628988, Int.ofNat 7327990, Int.negSucc 2353542,
    Int.negSucc 5431522, Int.ofNat 2094308, Int.ofNat 5856437, Int.negSucc 2803255, Int.negSucc 8908572, Int.ofNat 1394377, Int.ofNat 14187688, Int.ofNat 7219265,
    Int.negSucc 16656293, Int.negSucc 27090533, Int.ofNat 3200550, Int.ofNat 8905267, Int.ofNat 339959788, Int.negSucc 1345086924, Int.ofNat 3674285609, Int.negSucc 3947458250,
    Int.negSucc 15044563345, Int.ofNat 68922347772, Int.negSucc 122285411827, Int.ofNat 92629262979, Int.ofNat 39867361868, Int.negSucc 169792143669, Int.ofNat 192080170788, Int.negSucc 143958113894
],
  [
    Int.negSucc 31852411011186, Int.ofNat 23718976275751, Int.ofNat 40016743967740, Int.negSucc 44584611542493, Int.negSucc 1108763380402, Int.ofNat 27627856917859, Int.negSucc 13345248487442, Int.negSucc 6310626561492,
    Int.ofNat 8000034485478, Int.negSucc 1360447440842, Int.negSucc 1599786840250, Int.ofNat 975822397889, Int.negSucc 146865395938, Int.negSucc 57807095964, Int.ofNat 34871105625, Int.negSucc 9025111548,
    Int.ofNat 1517398501, Int.ofNat 28025589, Int.ofNat 108455082, Int.ofNat 17549993, Int.negSucc 64891655, Int.negSucc 102184359, Int.negSucc 78656954, Int.negSucc 24555404,
    Int.ofNat 42641023, Int.ofNat 122260835, Int.ofNat 88831373, Int.negSucc 104366092, Int.negSucc 156621523, Int.ofNat 45939880, Int.ofNat 140713019, Int.negSucc 5128046,
    Int.negSucc 94256717, Int.negSucc 11976056, Int.ofNat 55749452, Int.ofNat 17341751, Int.negSucc 34130286, Int.negSucc 23132550, Int.ofNat 22048474, Int.ofNat 38848018,
    Int.negSucc 886894, Int.negSucc 63480002, Int.negSucc 54117856, Int.negSucc 46027169, Int.ofNat 869354720, Int.negSucc 2830805925, Int.ofNat 6775556367, Int.negSucc 431170289,
    Int.negSucc 58474740891, Int.ofNat 187402741592, Int.negSucc 269730542351, Int.ofNat 115971182827, Int.ofNat 256633739407, Int.negSucc 548037330604, Int.ofNat 538925114677, Int.negSucc 382114736161
],
  [
    Int.ofNat 10023654746738, Int.negSucc 9818350108610, Int.negSucc 10361113346492, Int.ofNat 17838153517090, Int.negSucc 4703778851904, Int.negSucc 9687068726963, Int.ofNat 8339916949752, Int.ofNat 669390258872,
    Int.negSucc 3870072505419, Int.ofNat 1538194023838, Int.ofNat 403811365396, Int.negSucc 525981890632, Int.ofNat 173537740401, Int.negSucc 16880327904, Int.negSucc 5454359466, Int.ofNat 2488145278,
    Int.negSucc 567969306, Int.negSucc 69386851, Int.negSucc 87433115, Int.negSucc 17720816, Int.ofNat 51258344, Int.ofNat 85526609, Int.ofNat 67323432, Int.ofNat 11871980,
    Int.negSucc 46004674, Int.negSucc 87622278, Int.negSucc 55806335, Int.ofNat 73388161, Int.ofNat 113733211, Int.negSucc 28553566, Int.negSucc 106057847, Int.negSucc 1218561,
    Int.ofNat 70187316, Int.ofNat 12725238, Int.negSucc 36277616, Int.negSucc 15443822, Int.ofNat 12505035, Int.ofNat 15067174, Int.ofNat 4909482, Int.negSucc 11989399,
    Int.negSucc 22115789, Int.ofNat 600703, Int.ofNat 38846517, Int.ofNat 47967342, Int.negSucc 115201293, Int.ofNat 56269458, Int.ofNat 510836919, Int.negSucc 5319973152,
    Int.ofNat 19192643690, Int.negSucc 32044358561, Int.ofNat 13412031867, Int.ofNat 50816252887, Int.negSucc 120549239007, Int.ofNat 137500836374, Int.negSucc 98967099142, Int.ofNat 58320218241
],
  [
    Int.negSucc 37609704403755, Int.ofNat 20794189291392, Int.ofNat 54091717556672, Int.negSucc 40982167644127, Int.negSucc 16800426964339, Int.ofNat 29594876377623, Int.negSucc 3068389155546, Int.negSucc 11499712169450,
    Int.ofNat 5308668300353, Int.ofNat 1797417003190, Int.negSucc 2197817390696, Int.ofNat 482945871194, Int.ofNat 216325275196, Int.negSucc 175718189197, Int.ofNat 58079850519, Int.negSucc 11709550573,
    Int.ofNat 1561501608, Int.negSucc 104919935, Int.negSucc 10090332, Int.negSucc 28916990, Int.negSucc 23726578, Int.negSucc 3310178, Int.ofNat 16755520, Int.ofNat 9060946,
    Int.negSucc 6123298, Int.ofNat 20164653, Int.ofNat 21028721, Int.negSucc 45666775, Int.negSucc 37673590, Int.ofNat 48461422, Int.ofNat 37311596, Int.negSucc 35641502,
    Int.negSucc 26968920, Int.ofNat 19305918, Int.ofNat 18421088, Int.negSucc 4889561, Int.negSucc 16079318, Int.negSucc 10351340, Int.ofNat 17541629, Int.ofNat 35781786,
    Int.negSucc 8169805, Int.negSucc 77170976, Int.negSucc 43243982, Int.negSucc 21137767, Int.ofNat 1016938751, Int.negSucc 3573709092, Int.ofNat 9111691969, Int.negSucc 5080361677,
    Int.negSucc 58552013819, Int.ofNat 212728451730, Int.negSucc 334064924672, Int.ofNat 191911100528, Int.ofNat 225891982139, Int.negSucc 584834489615, Int.ofNat 606282566509, Int.negSucc 440249551020
],
  [
    Int.ofNat 22774569634067, Int.negSucc 9660613576523, Int.negSucc 35536297719798, Int.ofNat 20077174775951, Int.ofNat 16470233702590, Int.negSucc 16691290696842, Int.negSucc 3299545533480, Int.ofNat 8609494445782,
    Int.negSucc 1533150695842, Int.negSucc 2471966953649, Int.ofNat 1456513126969, Int.negSucc 20456528914, Int.negSucc 289397841223, Int.ofNat 150085181209, Int.negSucc 42042016726, Int.ofNat 7517441984,
    Int.negSucc 853931533, Int.ofNat 118022817, Int.ofNat 61814209, Int.ofNat 38772559, Int.negSucc 5217092, Int.negSucc 44106995, Int.negSucc 54553701, Int.negSucc 22632895,
    Int.ofNat 25058037, Int.ofNat 37795943, Int.ofNat 21551932, Int.negSucc 1669355, Int.negSucc 35128793, Int.negSucc 29461098, Int.ofNat 27256127, Int.ofNat 35266874,
    Int.negSucc 16301151, Int.negSucc 25662436, Int.ofNat 7864825, Int.ofNat 12382379, Int.negSucc 1416347, Int.ofNat 885302, Int.negSucc 3997910, Int.negSucc 18159263,
    Int.ofNat 2885593, Int.ofNat 44790573, Int.ofNat 22594469, Int.ofNat 4443065, Int.negSucc 581099118, Int.ofNat 2096299479, Int.negSucc 5468485977, Int.ofNat 3970246796,
    Int.ofNat 31059523195, Int.negSucc 119720850868, Int.ofNat 194732452878, Int.negSucc 122515233339, Int.negSucc 111462049162, Int.ofNat 320442703547, Int.negSucc 340402493998, Int.ofNat 249965133794
],
  [
    Int.negSucc 40931182940081, Int.ofNat 25061943786216, Int.ofNat 56562370897516, Int.negSucc 48532769347907, Int.negSucc 13062242342545, Int.ofNat 33229394185254, Int.negSucc 7616760560603, Int.negSucc 11151132247228,
    Int.ofNat 7172495296119, Int.ofNat 808832758690, Int.negSucc 2287953256307, Int.ofNat 751268570490, Int.ofNat 104026376360, Int.negSucc 155010401723, Int.ofNat 57511885274, Int.negSucc 12383196556,
    Int.ofNat 1783864456, Int.negSucc 62566073, Int.ofNat 36031896, Int.negSucc 19805378, Int.negSucc 50956469, Int.negSucc 48238326, Int.negSucc 17870952, Int.ofNat 4344652,
    Int.ofNat 17789998, Int.ofNat 64298666, Int.ofNat 49910824, Int.negSucc 84350448, Int.negSucc 97224938, Int.ofNat 65417391, Int.ofNat 93161268, Int.negSucc 36379717,
    Int.negSucc 63700352, Int.ofNat 11353539, Int.ofNat 36599694, Int.ofNat 7771167, Int.negSucc 19883916, Int.negSucc 24872707, Int.ofNat 7874884, Int.ofNat 46537686,
    Int.ofNat 16198610, Int.negSucc 72024322, Int.negSucc 77112084, Int.negSucc 57273828, Int.ofNat 978058399, Int.negSucc 3097082049, Int.ofNat 7312278491, Int.ofNat 410542410,
    Int.negSucc 67181197074, Int.ofNat 210401329873, Int.negSucc 297257414174, Int.ofNat 117995972341, Int.ofNat 301858226692, Int.negSucc 624365935633, Int.ofNat 608936331008, Int.negSucc 431091937141
],
  [
    Int.ofNat 77283960923339, Int.negSucc 51767384383989, Int.negSucc 102579411298702, Int.ofNat 98827224361533, Int.ofNat 15111980385517, Int.negSucc 64608760419562, Int.ofNat 22205496392378, Int.ofNat 18559182402453,
    Int.negSucc 16094046338501, Int.ofNat 571490780698, Int.ofNat 4129639107723, Int.negSucc 1831210857159, Int.ofNat 43898467242, Int.ofNat 226420845805, Int.negSucc 98163452763, Int.ofNat 22737542157,
    Int.negSucc 3504388479, Int.ofNat 36093773, Int.negSucc 154917206, Int.ofNat 469871, Int.ofNat 121959218, Int.ofNat 160272926, Int.ofNat 104538557, Int.ofNat 23659989,
    Int.negSucc 64486746, Int.negSucc 199734765, Int.negSucc 147917169, Int.ofNat 198929907, Int.ofNat 269371402, Int.negSucc 114781129, Int.negSucc 247555686, Int.ofNat 41260765,
    Int.ofNat 167271020, Int.ofNat 1007337, Int.negSucc 98428519, Int.negSucc 24113875, Int.ofNat 59232031, Int.ofNat 46447944, Int.negSucc 36652816, Int.negSucc 86900708,
    Int.negSucc 7309436, Int.ofNat 145799455, Int.ofNat 128651517, Int.ofNat 101119641, Int.negSucc 2000625481, Int.ofNat 6539733820, Int.negSucc 15751681248, Int.ofNat 1749137450,
    Int.ofNat 132678786621, Int.negSucc 429366212167, Int.ofNat 622569497335, Int.negSucc 275553254243, Int.negSucc 577486758958, Int.ofNat 1250206434362, Int.negSucc 1235121936437, Int.ofNat 878122490718
],
  [
    Int.negSucc 71923529547917, Int.ofNat 48279994945900, Int.ofNat 95368004149177, Int.negSucc 92140489110111, Int.negSucc 13845747846216, Int.ofNat 60174981346109, Int.negSucc 20845287140088, Int.negSucc 17218383600852,
    Int.ofNat 15038670375633, Int.negSucc 579656586814, Int.negSucc 3839837915846, Int.ofNat 1714152355882, Int.negSucc 46517578902, Int.negSucc 209185245770, Int.ofNat 91113062970, Int.negSucc 21136715127,
    Int.ofNat 3279711069, Int.negSucc 16976102, Int.ofNat 153112579, Int.negSucc 4805367, Int.negSucc 128046643, Int.negSucc 165094880, Int.negSucc 104191799, Int.negSucc 13163554,
    Int.ofNat 74440712, Int.ofNat 194968744, Int.ofNat 138823076, Int.negSucc 201820042, Int.negSucc 268662856, Int.ofNat 120746873, Int.ofNat 251751335, Int.negSucc 46257795,
    Int.negSucc 169713066, Int.ofNat 771739, Int.ofNat 95182130, Int.ofNat 25791806, Int.negSucc 48373143, Int.negSucc 48066541, Int.ofNat 17227310, Int.ofNat 79540776,
    Int.ofNat 31411279, Int.negSucc 116295176, Int.negSucc 140521607, Int.negSucc 121356492, Int.ofNat 1682330067, Int.negSucc 5205710851, Int.ofNat 11979442722, Int.ofNat 3248874243,
    Int.negSucc 121413308915, Int.ofNat 366740275839, Int.negSucc 502945766371, Int.ofNat 173060450118, Int.ofNat 561048575041, Int.negSucc 1107046084111, Int.ofNat 1062013671174, Int.negSucc 745119286038
]
]

private def cd_HH_l2a_c5_fst_p4 : List (List Int) := [
  [
    Int.ofNat 112473535004684, Int.negSucc 66628062656296, Int.negSucc 157549300499995, Int.ofNat 129741262539757, Int.ofNat 40700333117616, Int.negSucc 90368358777698, Int.ofNat 16991899373152, Int.ofNat 31896177067397,
    Int.negSucc 18423861191272, Int.negSucc 3278648951894, Int.ofNat 6382275311106, Int.negSucc 1856427530124, Int.negSucc 406891373204, Int.ofNat 459303030382, Int.negSucc 163278761152, Int.ofNat 34368175506,
    Int.negSucc 4811910775, Int.ofNat 229280960, Int.negSucc 53516738, Int.ofNat 57640922, Int.ofNat 104500846, Int.ofNat 81737094, Int.ofNat 15654410, Int.negSucc 5672364,
    Int.negSucc 16382024, Int.negSucc 135344203, Int.negSucc 113823533, Int.ofNat 185580509, Int.ofNat 203418377, Int.negSucc 151429102, Int.negSucc 191596714, Int.ofNat 90790428,
    Int.ofNat 132980594, Int.negSucc 37554554, Int.negSucc 83929489, Int.negSucc 2928828, Int.ofNat 61332325, Int.ofNat 44893164, Int.negSucc 53551966, Int.negSucc 116007298,
    Int.ofNat 12689144, Int.ofNat 227502674, Int.ofNat 150583999, Int.ofNat 90708792, Int.negSucc 3013147811, Int.ofNat 10338408584, Int.negSucc 25902268127, Int.ofNat 10965735197,
    Int.ofNat 182044507910, Int.negSucc 635332766663, Int.ofNat 972082389605, Int.negSucc 517666962284, Int.negSucc 735129933554, Int.ofNat 1781712017414, Int.negSucc 1817056629295, Int.ofNat 1310441044821
],
  [
    Int.negSucc 88264388117307, Int.ofNat 49218182557030, Int.ofNat 126548958144226, Int.negSucc 96853453485117, Int.negSucc 38530967422488, Int.ofNat 69628835977247, Int.negSucc 7935471508524, Int.negSucc 26752893222750,
    Int.ofNat 12697606749775, Int.ofNat 4021159179603, Int.negSucc 5139857293412, Int.ofNat 1172036669681, Int.ofNat 485149408204, Int.negSucc 406165967255, Int.ofNat 135329047380, Int.negSucc 27416493699,
    Int.ofNat 3680246306, Int.negSucc 237909301, Int.negSucc 17944641, Int.negSucc 69136068, Int.negSucc 62115805, Int.negSucc 15027078, Int.ofNat 36160232, Int.ofNat 24209134,
    Int.negSucc 9962669, Int.ofNat 52166371, Int.ofNat 52697994, Int.negSucc 115778954, Int.negSucc 98592540, Int.ofNat 121593273, Int.ofNat 98309166, Int.negSucc 87835972,
    Int.negSucc 70241920, Int.ofNat 44468491, Int.ofNat 45505471, Int.negSucc 5667656, Int.negSucc 34935217, Int.negSucc 33051070, Int.ofNat 31312225, Int.ofNat 90267430,
    Int.negSucc 924093, Int.negSucc 175072413, Int.negSucc 122612480, Int.negSucc 68925146, Int.ofNat 2298377979, Int.negSucc 7854420966, Int.ofNat 19669427302, Int.negSucc 8224606679,
    Int.negSucc 138811911353, Int.ofNat 483701160919, Int.negSucc 739219107717, Int.ofNat 392136254655, Int.ofNat 562170898650, Int.negSucc 1358754002846, Int.ofNat 1385434276055, Int.negSucc 999745466588
],
  [
    Int.ofNat 114462471333972, Int.negSucc 68453446316600, Int.negSucc 159719914318155, Int.ofNat 133080743709412, Int.ofNat 40026493341385, Int.negSucc 92233703382018, Int.ofNat 18432350290535, Int.ofNat 32092652764621,
    Int.negSucc 19119159609364, Int.negSucc 3030371430531, Int.ofNat 6466412093283, Int.negSucc 1948932646004, Int.negSucc 379196253375, Int.ofNat 457777069746, Int.negSucc 164652494671, Int.ofNat 34882733271,
    Int.negSucc 4910930525, Int.ofNat 230169893, Int.negSucc 59061784, Int.ofNat 56693037, Int.ofNat 106724363, Int.ofNat 84931778, Int.ofNat 17745919, Int.negSucc 3397686,
    Int.negSucc 14330698, Int.negSucc 140733729, Int.negSucc 121259024, Int.ofNat 191319288, Int.ofNat 212061879, Int.negSucc 156082828, Int.negSucc 198261834, Int.ofNat 92588313,
    Int.ofNat 137321158, Int.negSucc 35315219, Int.negSucc 87083612, Int.negSucc 9404004, Int.ofNat 63358631, Int.ofNat 55141331, Int.negSucc 51916575, Int.negSucc 128000325,
    Int.ofNat 3325062, Int.ofNat 235806942, Int.ofNat 169658631, Int.ofNat 102118023, Int.negSucc 3060947365, Int.ofNat 10348479028, Int.negSucc 25695416097, Int.ofNat 9088606768,
    Int.ofNat 188788370352, Int.negSucc 646530522097, Int.ofNat 976407384110, Int.negSucc 498848276481, Int.negSucc 779062814322, Int.ofNat 1832257141204, Int.negSucc 1854796101142, Int.ofNat 1334324503382
],
  [
    Int.negSucc 131142060166595, Int.ofNat 82961359540852, Int.ofNat 178694330014095, Int.negSucc 159802696964787, Int.negSucc 36122955010358, Int.ofNat 107576801216102, Int.negSucc 29093560886665, Int.negSucc 34225004357425,
    Int.ofNat 24505778849229, Int.ofNat 1332675543731, Int.negSucc 7214632582957, Int.ofNat 2653598596181, Int.ofNat 189495029202, Int.negSucc 456942799830, Int.ofNat 178018113539, Int.negSucc 39307824438,
    Int.ofNat 5767242634, Int.negSucc 179157273, Int.ofNat 155566109, Int.negSucc 29480333, Int.negSucc 150792183, Int.negSucc 168805467, Int.negSucc 91321834, Int.negSucc 25734318,
    Int.ofNat 49154113, Int.ofNat 240398981, Int.ofNat 192954139, Int.negSucc 262337142, Int.negSucc 332015965, Int.ofNat 174098833, Int.ofNat 302728729, Int.negSucc 81260085,
    Int.negSucc 206861702, Int.ofNat 18200100, Int.ofNat 129602019, Int.ofNat 22542019, Int.negSucc 92400653, Int.negSucc 66453944, Int.ofNat 76052588, Int.ofNat 148200286,
    Int.negSucc 18076073, Int.negSucc 276438867, Int.negSucc 187312421, Int.negSucc 119218881, Int.ofNat 3613750051, Int.negSucc 12277871701, Int.ofNat 30526423810, Int.negSucc 11160183334,
    Int.negSucc 222488229207, Int.ofNat 764380988257, Int.negSucc 1157068620304, Int.ofNat 595750315867, Int.ofNat 914080293420, Int.negSucc 2160969646167, Int.ofNat 2189525561541, Int.negSucc 1574743383929
],
  [
    Int.ofNat 108818567813953, Int.negSucc 68910153628228, Int.negSucc 148209343296951, Int.ofNat 132715070443849, Int.ofNat 29822407868039, Int.negSucc 89294926755756, Int.ofNat 24265459172496, Int.ofNat 28359948306145,
    Int.negSucc 20375142569498, Int.negSucc 1072538698479, Int.ofNat 5983640619811, Int.negSucc 2208511623062, Int.negSucc 153401415014, Int.ofNat 378106541522, Int.negSucc 147549541575, Int.ofNat 32604708850,
    Int.negSucc 4790348434, Int.ofNat 145002012, Int.negSucc 131300006, Int.ofNat 25168691, Int.ofNat 128112427, Int.ofNat 143480377, Int.ofNat 77368681, Int.ofNat 19764885,
    Int.negSucc 43565462, Int.negSucc 201600774, Int.negSucc 160778978, Int.ofNat 221262360, Int.ofNat 279568163, Int.negSucc 147404825, Int.negSucc 255812322, Int.ofNat 69000361,
    Int.ofNat 174670805, Int.negSucc 15220459, Int.negSucc 108410213, Int.negSucc 19842400, Int.ofNat 75396981, Int.ofNat 56783462, Int.negSucc 59538451, Int.negSucc 123402349,
    Int.ofNat 9380052, Int.ofNat 225778656, Int.ofNat 160762427, Int.ofNat 105108783, Int.negSucc 2962129162, Int.ofNat 9998692011, Int.negSucc 24744317252, Int.ofNat 8132834845,
    Int.ofNat 184452734089, Int.negSucc 627664061449, Int.ofNat 943832737809, Int.negSucc 475592377045, Int.negSucc 765432807810, Int.ofNat 1783136552544, Int.negSucc 1799644057724, Int.ofNat 1292244259412
],
  [
    Int.negSucc 118842221966855, Int.ofNat 68009991033953, Int.ofNat 168734510313729, Int.negSucc 133218983680111, Int.negSucc 48130364084759, Int.ofNat 94470322719322, Int.negSucc 13751956777767, Int.negSucc 35032144596570,
    Int.ofNat 18090772021557, Int.ofNat 4590182081721, Int.negSucc 6843149505798, Int.ofNat 1738633991453, Int.ofNat 559370176507, Int.negSucc 520916686662, Int.ofNat 178129514654, Int.negSucc 36684625479,
    Int.ofNat 4969356305, Int.negSucc 326618145, Int.negSucc 8938167, Int.negSucc 66177264, Int.negSucc 58196162, Int.negSucc 9941410, Int.ofNat 35682176, Int.negSucc 3474962,
    Int.negSucc 36869241, Int.ofNat 81182584, Int.ofNat 91735046, Int.negSucc 131359127, Int.negSucc 124986294, Int.ofNat 125532817, Int.ofNat 109813866, Int.negSucc 87031552,
    Int.negSucc 79678603, Int.ofNat 45572760, Int.ofNat 65019984, Int.negSucc 10850259, Int.negSucc 73276411, Int.negSucc 33894659, Int.ofNat 93151022, Int.ofNat 126275227,
    Int.negSucc 70921008, Int.negSucc 289175302, Int.negSucc 108880969, Int.negSucc 23432110, Int.ofNat 3607960684, Int.negSucc 13039773667, Int.ofNat 33890544079, Int.negSucc 23967047628,
    Int.negSucc 195172096995, Int.ofNat 747030704211, Int.negSucc 1210177837251, Int.ofNat 753846253917, Int.ofNat 706657397839, Int.negSucc 2004353632614, Int.ofNat 2121327634222, Int.negSucc 1553766911141
],
  [
    Int.ofNat 50170142356609, Int.negSucc 22705003110543, Int.negSucc 76927410436484, Int.ofNat 46526134326692, Int.ofNat 33211924519099, Int.negSucc 37352190237497, Int.negSucc 4758370321152, Int.ofNat 18151545691534,
    Int.negSucc 4188154022090, Int.negSucc 4770523680981, Int.ofNat 3143970442502, Int.negSucc 175866130103, Int.negSucc 560879580912, Int.ofNat 309387542619, Int.negSucc 89278722778, Int.ofNat 16378100326,
    Int.negSucc 1879115330, Int.ofNat 280312294, Int.ofNat 133482233, Int.ofNat 62374385, Int.negSucc 43380260, Int.negSucc 120214123, Int.negSucc 118544379, Int.negSucc 15797206,
    Int.ofNat 87630215, Int.ofNat 84529388, Int.ofNat 32029198, Int.negSucc 35935658, Int.negSucc 98824889, Int.negSucc 26897326, Int.ofNat 95739328, Int.ofNat 49564495,
    Int.negSucc 59535174, Int.negSucc 43667608, Int.ofNat 17830946, Int.ofNat 28518751, Int.ofNat 21449729, Int.negSucc 3428775, Int.negSucc 57671861, Int.negSucc 51441937,
    Int.ofNat 70589354, Int.ofNat 156708867, Int.ofNat 3006571, Int.negSucc 57064681, Int.negSucc 1797201955, Int.ofNat 7018070221, Int.negSucc 19195543192, Int.ofNat 20785233362,
    Int.ofNat 78364427832, Int.negSucc 360162791224, Int.ofNat 639431317492, Int.negSucc 484337683087, Int.negSucc 209524125093, Int.ofNat 891486465952, Int.negSucc 1011227389682, Int.ofNat 761304322887
],
  [
    Int.negSucc 25849926956240, Int.ofNat 11080129960942, Int.ofNat 40220006164998, Int.negSucc 22969802427523, Int.negSucc 18432735838999, Int.ofNat 18976441623900, Int.ofNat 3536461022125, Int.negSucc 9689807893985,
    Int.ofNat 1799212300594, Int.ofNat 2747902844130, Int.negSucc 1644050790105, Int.ofNat 32363579571, Int.ofNat 322608657920, Int.negSucc 168612209341, Int.ofNat 47451879971, Int.negSucc 8544642926,
    Int.ofNat 918915465, Int.negSucc 186402477, Int.negSucc 96828988, Int.negSucc 29055161, Int.ofNat 52912799, Int.ofNat 101249040, Int.ofNat 84019377, Int.negSucc 4135443,
    Int.negSucc 77390346, Int.negSucc 71195884, Int.negSucc 24787271, Int.ofNat 54329763, Int.ofNat 95214473, Int.negSucc 9563047, Int.negSucc 98371256, Int.negSucc 15442246,
    Int.ofNat 62961350, Int.ofNat 21672410, Int.negSucc 19641849, Int.negSucc 19717059, Int.negSucc 20461964, Int.ofNat 6754315, Int.ofNat 56294827, Int.ofNat 33121300,
    Int.negSucc 74075031, Int.negSucc 116563986, Int.ofNat 27372735, Int.ofNat 74394617, Int.ofNat 1229594683, Int.negSucc 5055654234, Int.ofNat 14240913683, Int.negSucc 18436478274,
    Int.negSucc 44684532362, Int.ofNat 240892879753, Int.negSucc 455130959001, Int.ofNat 383182001760, Int.ofNat 75917644838, Int.negSucc 559618532793, Int.ofNat 670625326221, Int.negSucc 514988341085
]
]

private def cd_HH_l2a_c5_fst_p5 : List (List Int) := [
  [
    Int.ofNat 6786737862594, Int.negSucc 4685411553897, Int.negSucc 8870987656314, Int.ofNat 8900465498363, Int.ofNat 1015366916714, Int.negSucc 5718138729849, Int.ofNat 2200798474806, Int.ofNat 1536691989033,
    Int.negSucc 1487589325222, Int.ofNat 119048759346, Int.ofNat 353133581062, Int.negSucc 172480303248, Int.ofNat 11097809677, Int.ofNat 17782360458, Int.negSucc 8292055280, Int.ofNat 2007120175,
    Int.negSucc 259636454, Int.ofNat 50876122, Int.ofNat 6933161, Int.negSucc 19649488, Int.negSucc 36671252, Int.negSucc 32768219, Int.negSucc 6029334, Int.ofNat 36696586,
    Int.ofNat 40366073, Int.ofNat 4431632, Int.negSucc 15198853, Int.negSucc 35808628, Int.negSucc 28503507, Int.ofNat 39695297, Int.ofNat 43834130, Int.negSucc 27229591,
    Int.negSucc 28408435, Int.ofNat 8589568, Int.ofNat 259786, Int.ofNat 9003749, Int.ofNat 31350796, Int.negSucc 13805102, Int.negSucc 65001691, Int.negSucc 11117699,
    Int.ofNat 88936133, Int.ofNat 81082786, Int.negSucc 64904356, Int.negSucc 87845904, Int.negSucc 820515426, Int.ofNat 3743625114, Int.negSucc 11023435119, Int.ofNat 17657277366,
    Int.ofNat 19206454483, Int.negSucc 156076729321, Int.ofNat 329781037852, Int.negSucc 323923537728, Int.ofNat 33699627370, Int.ofNat 313295865818, Int.negSucc 422991229322, Int.ofNat 336062081922
],
  [
    Int.ofNat 57341329661593, Int.negSucc 32867079360138, Int.negSucc 81368149340532, Int.ofNat 64365079139600, Int.ofNat 23119393735103, Int.negSucc 45613770266068, Int.ofNat 6723187299199, Int.ofNat 16884307294205,
    Int.negSucc 8762809561254, Int.negSucc 2192324858160, Int.ofNat 3302133479136, Int.negSucc 844644802558, Int.negSucc 266859403701, Int.ofNat 250581002374, Int.negSucc 85828372147, Int.ofNat 17665587897,
    Int.negSucc 2442710540, Int.ofNat 116880419, Int.negSucc 12651968, Int.ofNat 50222880, Int.ofNat 69569405, Int.ofNat 44499657, Int.negSucc 5948096, Int.negSucc 29515451,
    Int.negSucc 20565099, Int.negSucc 56861769, Int.negSucc 42954542, Int.ofNat 110753240, Int.ofNat 105983395, Int.negSucc 106893688, Int.negSucc 110317410, Int.ofNat 71160780,
    Int.ofNat 76029669, Int.negSucc 28946943, Int.negSucc 38940194, Int.negSucc 8223063, Int.ofNat 11389528, Int.ofNat 38234725, Int.ofNat 13174595, Int.negSucc 63946807,
    Int.negSucc 53223594, Int.ofNat 80379312, Int.ofNat 131845602, Int.ofNat 104495006, Int.negSucc 1151045105, Int.ofNat 3306562196, Int.negSucc 7194623190, Int.negSucc 5543562732,
    Int.ofNat 89263479172, Int.negSucc 252578067639, Int.ofNat 326037021067, Int.negSucc 74911900424, Int.negSucc 435343797875, Int.ofNat 792582106098, Int.negSucc 740429897101, Int.ofNat 514514425995
],
  [
    Int.negSucc 62023291713901, Int.ofNat 40708944214956, Int.ofNat 83117918611360, Int.negSucc 77960577848744, Int.negSucc 13926396439007, Int.ofNat 51501832736371, Int.negSucc 16348004134863, Int.negSucc 15366279900904,
    Int.ofNat 12437013802413, Int.negSucc 63343771947, Int.negSucc 3350594646275, Int.ofNat 1392187774561, Int.ofNat 9915859443, Int.negSucc 194179536206, Int.ofNat 80746575283, Int.negSucc 18353028666,
    Int.ofNat 2807388762, Int.negSucc 28563078, Int.ofNat 110268317, Int.negSucc 21558999, Int.negSucc 114582687, Int.negSucc 131340150, Int.negSucc 69179193, Int.ofNat 7875433,
    Int.ofNat 62467455, Int.ofNat 148017070, Int.ofNat 105309049, Int.negSucc 177200092, Int.negSucc 220013191, Int.ofNat 124383344, Int.ofNat 212479043, Int.negSucc 59631614,
    Int.negSucc 143141748, Int.ofNat 8048768, Int.ofNat 75453395, Int.ofNat 30080460, Int.negSucc 27012233, Int.negSucc 58999462, Int.negSucc 14688405, Int.ofNat 80794669,
    Int.ofNat 74251990, Int.negSucc 82365254, Int.negSucc 170851242, Int.negSucc 147864624, Int.ofNat 1198528836, Int.negSucc 3086210516, Int.ofNat 5945009228, Int.ofNat 11489484427,
    Int.negSucc 104819312195, Int.ofNat 269720456280, Int.negSucc 314206599732, Int.ofNat 6451245573, Int.ofNat 545126057858, Int.negSucc 893065582658, Int.ofNat 799506599498, Int.negSucc 544113112757
],
  [
    Int.ofNat 112353170248745, Int.negSucc 73557274196367, Int.negSucc 150738212668430, Int.ofNat 140920537994408, Int.ofNat 25617357741109, Int.negSucc 93206331952806, Int.ofNat 29291327390675, Int.ofNat 27929308298901,
    Int.negSucc 22418837443897, Int.ofNat 29331198861, Int.ofNat 6074941620672, Int.negSucc 2503795481741, Int.negSucc 28201818733, Int.ofNat 354498200513, Int.negSucc 146700521712, Int.ofNat 33301564984,
    Int.negSucc 5034919002, Int.ofNat 95561718, Int.negSucc 180880986, Int.ofNat 19958284, Int.ofNat 163412279, Int.ofNat 195450681, Int.ofNat 113070682, Int.ofNat 18449486,
    Int.negSucc 72928160, Int.negSucc 248815391, Int.negSucc 191092908, Int.ofNat 270167703, Int.ofNat 349053216, Int.negSucc 175625091, Int.negSucc 323365288, Int.ofNat 76918397,
    Int.ofNat 218991570, Int.negSucc 7760852, Int.negSucc 128329727, Int.negSucc 38828775, Int.ofNat 74251783, Int.ofNat 81596907, Int.negSucc 35777647, Int.negSucc 141028734,
    Int.negSucc 39447224, Int.ofNat 211198053, Int.ofNat 221639019, Int.ofNat 166666487, Int.negSucc 2799646392, Int.ofNat 8802564544, Int.negSucc 20651140821, Int.negSucc 2177350546,
    Int.ofNat 194354032960, Int.negSucc 603342889206, Int.ofNat 846211339212, Int.negSucc 324827448170, Int.negSucc 880551761270, Int.ofNat 1799391066366, Int.negSucc 1748259260306, Int.ofNat 1235662573006
],
  [
    Int.negSucc 124810228113949, Int.ofNat 75730861110996, Int.ofNat 173123461308194, Int.negSucc 146870612672169, Int.negSucc 41299619991180, Int.ofNat 101021720161542, Int.negSucc 22017451511493, Int.negSucc 34375062863708,
    Int.ofNat 21469391474949, Int.ofNat 2788819439197, Int.negSucc 7002558230335, Int.ofNat 2225531149829, Int.ofNat 354773990306, Int.negSucc 482923276333, Int.ofNat 176985409392, Int.negSucc 37890224064,
    Int.ofNat 5365854932, Int.negSucc 253913557, Int.ofNat 73068168, Int.negSucc 47547740, Int.negSucc 103081415, Int.negSucc 87222089, Int.negSucc 26031410, Int.negSucc 15504868,
    Int.ofNat 2338064, Int.ofNat 159418957, Int.ofNat 144389843, Int.negSucc 196402078, Int.negSucc 228170873, Int.ofNat 151218114, Int.ofNat 204972128, Int.negSucc 85128698,
    Int.negSucc 142268882, Int.ofNat 30286382, Int.ofNat 97204991, Int.ofNat 10794330, Int.negSucc 82793128, Int.negSucc 58025984, Int.ofNat 81868885, Int.ofNat 145593951,
    Int.negSucc 36034778, Int.negSucc 286234240, Int.negSucc 161940897, Int.negSucc 79015405, Int.ofNat 3599951192, Int.negSucc 12491134662, Int.ofNat 31595761206, Int.negSucc 15818695749,
    Int.negSucc 211342020915, Int.ofNat 754224560222, Int.negSucc 1170706106847, Int.ofNat 650339558917, Int.ofNat 834470131279, Int.negSucc 2094550818793, Int.ofNat 2156140618604, Int.negSucc 1562089551647
],
  [
    Int.ofNat 54444482929002, Int.negSucc 26130891498459, Int.negSucc 82065486653996, Int.ofNat 52900815324610, Int.ofNat 32835651316189, Int.negSucc 41157711149422, Int.negSucc 2538849794603, Int.ofNat 18858126438670,
    Int.negSucc 5399489009965, Int.negSucc 4472549206011, Int.ofNat 3347336457836, Int.negSucc 329020459876, Int.negSucc 528113940566, Int.ofNat 313519810004, Int.negSucc 93392139325, Int.ofNat 17553851058,
    Int.negSucc 2085600680, Int.ofNat 279467831, Int.ofNat 121445062, Int.ofNat 61672549, Int.negSucc 35503211, Int.negSucc 109709816, Int.negSucc 111933774, Int.negSucc 13645549,
    Int.ofNat 85822181, Int.ofNat 71427130, Int.ofNat 19488665, Int.negSucc 21814215, Int.negSucc 79137437, Int.negSucc 36751542, Int.ofNat 78409097, Int.ofNat 53414269,
    Int.negSucc 48057366, Int.negSucc 41347306, Int.ofNat 11044213, Int.ofNat 20571217, Int.ofNat 24546985, Int.ofNat 9203383, Int.negSucc 54997011, Int.negSucc 66242904,
    Int.ofNat 57614895, Int.ofNat 167087658, Int.ofNat 29118519, Int.negSucc 38816349, Int.negSucc 1881986824, Int.ofNat 7106273246, Int.negSucc 19096816287, Int.ofNat 18266238980,
    Int.ofNat 88953668723, Int.negSucc 380066876976, Int.ofNat 652256706518, Int.negSucc 462182744263, Int.negSucc 274896524438, Int.ofNat 973048302059, Int.negSucc 1075104939225, Int.ofNat 802386802947
],
  [
    Int.negSucc 36729934281293, Int.ofNat 13145037092969, Int.ofNat 59612343090170, Int.negSucc 28434920496248, Int.negSucc 31769723924421, Int.ofNat 25869316008912, Int.ofNat 9595762552118, Int.negSucc 15223226067770,
    Int.ofNat 1064250181987, Int.ofNat 5130181066250, Int.negSucc 2446436554613, Int.negSucc 195480124972, Int.ofNat 598893593806, Int.negSucc 278295394416, Int.ofNat 73516484373, Int.negSucc 12525428486,
    Int.ofNat 1212707909, Int.negSucc 325189708, Int.negSucc 193504814, Int.negSucc 57323442, Int.ofNat 102841010, Int.ofNat 196409796, Int.ofNat 164251181, Int.ofNat 3269342,
    Int.negSucc 139799536, Int.negSucc 152348853, Int.negSucc 66095419, Int.ofNat 114718325, Int.ofNat 199254993, Int.negSucc 22421009, Int.negSucc 199045801, Int.negSucc 29201032,
    Int.ofNat 128336232, Int.ofNat 41736343, Int.negSucc 47335834, Int.negSucc 37377223, Int.negSucc 23651214, Int.ofNat 15550678, Int.ofNat 84718477, Int.ofNat 47108436,
    Int.negSucc 117714576, Int.negSucc 177962204, Int.ofNat 52334217, Int.ofNat 129435289, Int.ofNat 1835323259, Int.negSucc 7675249877, Int.ofNat 21842203718, Int.negSucc 29817052766,
    Int.negSucc 61697627579, Int.ofNat 356134443172, Int.negSucc 688355359229, Int.ofNat 599914644482, Int.ofNat 76077334594, Int.negSucc 806955424679, Int.ofNat 988814299111, Int.negSucc 765392107908
],
  [
    Int.negSucc 18175585855675, Int.ofNat 14916425272084, Int.ofNat 21530706012135, Int.negSucc 27680795860205, Int.ofNat 2316911577865, Int.ofNat 16366627146107, Int.negSucc 10038094598749, Int.negSucc 2848040641826,
    Int.ofNat 5366582320590, Int.negSucc 1423825424694, Int.negSucc 859132074317, Int.ofNat 687018116885, Int.negSucc 158932622975, Int.negSucc 12429645369, Int.ofNat 16659493546, Int.negSucc 4903363219,
    Int.ofNat 987926952, Int.ofNat 118138379, Int.ofNat 124471942, Int.negSucc 6560798, Int.negSucc 118339304, Int.negSucc 154523844, Int.negSucc 93622186, Int.ofNat 27091144,
    Int.ofNat 105540690, Int.ofNat 131473631, Int.ofNat 66643910, Int.negSucc 154808642, Int.negSucc 199586541, Int.ofNat 98600208, Int.ofNat 205810668, Int.negSucc 39838199,
    Int.negSucc 136248981, Int.negSucc 1974326, Int.ofNat 55926382, Int.ofNat 30019612, Int.ofNat 12408964, Int.negSucc 39892027, Int.negSucc 73294178, Int.ofNat 16214598,
    Int.ofNat 126838767, Int.ofNat 64077768, Int.negSucc 139992333, Int.negSucc 170358897, Int.negSucc 427521184, Int.ofNat 2943065366, Int.negSucc 10052707775, Int.ofNat 25365654989,
    Int.negSucc 23896997837, Int.negSucc 61243236689, Int.ofNat 241386756110, Int.negSucc 369158285588, Int.ofNat 276462792755, Int.negSucc 28849734406, Int.negSucc 139499221565, Int.ofNat 152087911712
]
]

private def cd_HH_l2a_c5_fst_p6 : List (List Int) := [
  [
    Int.ofNat 71697812559364, Int.negSucc 41209036203025, Int.negSucc 101633313016739, Int.ofNat 80663148587711, Int.ofNat 28665930170412, Int.negSucc 57082582619479, Int.ofNat 8604874115487, Int.ofNat 21049366269905,
    Int.negSucc 11022046551820, Int.negSucc 2688121242419, Int.ofNat 4124338336457, Int.negSucc 1066710887055, Int.negSucc 327538097736, Int.ofNat 311636339160, Int.negSucc 107053195745, Int.ofNat 22067475229,
    Int.negSucc 3064436686, Int.ofNat 138435644, Int.negSucc 19612627, Int.ofNat 65624935, Int.ofNat 94315714, Int.ofNat 62939981, Int.negSucc 5078133, Int.negSucc 41928406,
    Int.negSucc 32102695, Int.negSucc 74764733, Int.negSucc 54381930, Int.ofNat 147168959, Int.ofNat 141376660, Int.negSucc 142002003, Int.negSucc 148537873, Int.ofNat 94036533,
    Int.ofNat 101990773, Int.negSucc 36935354, Int.negSucc 50308131, Int.negSucc 13595233, Int.ofNat 10245597, Int.ofNat 53019218, Int.ofNat 26939451, Int.negSucc 81955140,
    Int.negSucc 83158694, Int.ofNat 90854482, Int.ofNat 181071826, Int.ofNat 148329060, Int.negSucc 1335970971, Int.ofNat 3590139371, Int.negSucc 7305891946, Int.negSucc 10213637723,
    Int.ofNat 111290702407, Int.negSucc 297081442631, Int.ofNat 360955936005, Int.negSucc 39311855704, Int.negSucc 565378532172, Int.ofNat 963575385180, Int.negSucc 877486512423, Int.ofNat 602592933034
],
  [
    Int.negSucc 50889855581356, Int.ofNat 29798306789542, Int.ofNat 71614048022781, Int.negSucc 58138360998605, Int.negSucc 19161103966392, Int.ofNat 40738325026751, Int.negSucc 7075660186048, Int.negSucc 14624280477281,
    Int.ofNat 8134724863219, Int.ofNat 1647421530746, Int.negSucc 2901977002736, Int.ofNat 807343329140, Int.ofNat 202975266777, Int.negSucc 213007174458, Int.ofNat 74706287574, Int.negSucc 15581588034,
    Int.ofNat 2184170671, Int.negSucc 102486516, Int.ofNat 9127933, Int.negSucc 51516996, Int.negSucc 67581667, Int.negSucc 39739785, Int.ofNat 11969465, Int.ofNat 34329079,
    Int.ofNat 16219536, Int.ofNat 46542080, Int.ofNat 39850634, Int.negSucc 107591099, Int.negSucc 100024239, Int.ofNat 112044293, Int.ofNat 105341751, Int.negSucc 75767489,
    Int.negSucc 71986014, Int.ofNat 25057648, Int.ofNat 34556060, Int.ofNat 23234194, Int.negSucc 2393149, Int.negSucc 60627015, Int.negSucc 35538050, Int.ofNat 80137234,
    Int.ofNat 94199716, Int.negSucc 65046111, Int.negSucc 176261092, Int.negSucc 138467544, Int.ofNat 839202059, Int.negSucc 1700361075, Int.ofNat 2327732396, Int.ofNat 14162886094,
    Int.negSucc 84910292090, Int.ofNat 192245039825, Int.negSucc 187102337181, Int.negSucc 75683460470, Int.ofNat 477381179689, Int.negSucc 691267170226, Int.ofNat 586044237586, Int.negSucc 389939186419
],
  [
    Int.ofNat 87779004376300, Int.negSucc 55727672093983, Int.negSucc 119414672981648, Int.ofNat 107278736792565, Int.ofNat 23740970089815, Int.negSucc 72073680781380, Int.ofNat 19826663879498, Int.ofNat 22782004642714,
    Int.negSucc 16510135297745, Int.negSucc 795665984335, Int.ofNat 4817034974801, Int.negSucc 1793210908043, Int.negSucc 116421756637, Int.ofNat 302883011623, Int.negSucc 118704547871, Int.ofNat 26282700711,
    Int.negSucc 3846690053, Int.ofNat 146199140, Int.negSucc 79971908, Int.ofNat 30666904, Int.ofNat 91300997, Int.ofNat 87715708, Int.ofNat 34533388, Int.ofNat 9755914,
    Int.negSucc 11144624, Int.negSucc 135130832, Int.negSucc 123034330, Int.ofNat 166940796, Int.ofNat 200976741, Int.negSucc 128933149, Int.negSucc 182096786, Int.ofNat 68801071,
    Int.ofNat 124426993, Int.negSucc 12668895, Int.negSucc 79064690, Int.negSucc 33750705, Int.ofNat 54299100, Int.ofNat 78791072, Int.negSucc 29885201, Int.negSucc 134917663,
    Int.negSucc 35236216, Int.ofNat 193909988, Int.ofNat 193649994, Int.ofNat 120409063, Int.negSucc 2310470042, Int.ofNat 7197486650, Int.negSucc 16907835014, Int.negSucc 1525888389,
    Int.ofNat 158511108690, Int.negSucc 493371646561, Int.ofNat 692873537175, Int.negSucc 266853622648, Int.negSucc 720389392683, Int.ofNat 1475342437359, Int.negSucc 1437276595843, Int.ofNat 1019770386883
],
  [
    Int.negSucc 94912069463225, Int.ofNat 58167169948700, Int.ofNat 131097422848437, Int.negSucc 112616653372020, Int.negSucc 30149595557103, Int.ofNat 77045260649536, Int.negSucc 17766159031998, Int.negSucc 25796592591015,
    Int.ofNat 16649904947255, Int.ofNat 1844231742617, Int.negSucc 5295679024115, Int.ofNat 1744289209757, Int.ofNat 238961474862, Int.negSucc 358606086038, Int.ofNat 133241089840, Int.negSucc 28754259871,
    Int.ofNat 4046793583, Int.negSucc 237858263, Int.ofNat 33386510, Int.negSucc 23959510, Int.negSucc 38494674, Int.negSucc 21742342, Int.ofNat 907886, Int.negSucc 37042908,
    Int.negSucc 43341528, Int.ofNat 96353366, Int.ofNat 112486087, Int.negSucc 106564734, Int.negSucc 128375172, Int.ofNat 82608228, Int.ofNat 99605092, Int.negSucc 46587010,
    Int.negSucc 70902490, Int.ofNat 14902139, Int.ofNat 65167045, Int.ofNat 10663047, Int.negSucc 80789526, Int.negSucc 49173132, Int.ofNat 100238322, Int.ofNat 133043537,
    Int.negSucc 72496543, Int.negSucc 276199189, Int.negSucc 100470113, Int.negSucc 7069415, Int.ofNat 3189290557, Int.negSucc 11444573707, Int.ofNat 29700339846, Int.negSucc 20816593718,
    Int.negSucc 172325418147, Int.ofNat 657682247932, Int.negSucc 1063113842531, Int.ofNat 658004524408, Int.ofNat 629749801974, Int.negSucc 1772023399960, Int.ofNat 1874367916616, Int.negSucc 1374578090885
],
  [
    Int.negSucc 688662991005, Int.ofNat 6144833953988, Int.negSucc 4468667196865, Int.negSucc 10077430454649, Int.ofNat 12050556038083, Int.ofNat 2987940718713, Int.negSucc 10187775280034, Int.ofNat 2997052736594,
    Int.ofNat 3414955085969, Int.negSucc 2681830016622, Int.ofNat 199942302752, Int.ofNat 546157556969, Int.negSucc 308079304433, Int.ofNat 82629488143, Int.negSucc 12452710109, Int.ofNat 671487784,
    Int.ofNat 296319573, Int.ofNat 193817546, Int.ofNat 156170661, Int.ofNat 18339149, Int.negSucc 116485209, Int.negSucc 176754849, Int.negSucc 125695039, Int.ofNat 13796955,
    Int.ofNat 122687061, Int.ofNat 147801473, Int.ofNat 70506595, Int.negSucc 145496176, Int.negSucc 208153256, Int.ofNat 70494753, Int.ofNat 211356775, Int.negSucc 12814154,
    Int.negSucc 138914195, Int.negSucc 15902637, Int.ofNat 56337863, Int.ofNat 28252156, Int.ofNat 12909649, Int.negSucc 23754907, Int.negSucc 70298049, Int.negSucc 12496165,
    Int.ofNat 110683367, Int.ofNat 101362694, Int.negSucc 94251420, Int.negSucc 146388369, Int.negSucc 836653774, Int.ofNat 4143907231, Int.negSucc 12783060686, Int.ofNat 24351323627,
    Int.ofNat 5305729388, Int.negSucc 148166765855, Int.ofNat 358763377735, Int.negSucc 405837711082, Int.ofNat 137829476633, Int.ofNat 238950276694, Int.negSucc 396240622037, Int.ofNat 333757588593
],
  [
    Int.ofNat 43644484458949, Int.negSucc 36979644049743, Int.negSucc 50590302629953, Int.ofNat 68340017625005, Int.negSucc 8080723254050, Int.negSucc 39761720823175, Int.ofNat 26157495254603, Int.ofNat 6159351708014,
    Int.negSucc 13542100667663, Int.ofNat 3972743999582, Int.ofNat 2006669481034, Int.negSucc 1755108166538, Int.ofNat 443852462995, Int.ofNat 12500468148, Int.negSucc 37281271367, Int.ofNat 11657908251,
    Int.negSucc 2315975411, Int.negSucc 214857025, Int.negSucc 277199362, Int.negSucc 22779242, Int.ofNat 207710347, Int.ofNat 301299967, Int.ofNat 208425912, Int.negSucc 1741663,
    Int.negSucc 178038771, Int.negSucc 289583975, Int.negSucc 173357909, Int.ofNat 288315219, Int.ofNat 404618951, Int.negSucc 153462769, Int.negSucc 394269837, Int.ofNat 40868454,
    Int.ofNat 261368278, Int.ofNat 23462593, Int.negSucc 123738203, Int.negSucc 58696917, Int.ofNat 17195495, Int.ofNat 71918486, Int.ofNat 71453386, Int.negSucc 51234779,
    Int.negSucc 157781646, Int.negSucc 35234040, Int.ofNat 217047248, Int.ofNat 252249624, Int.negSucc 70428368, Int.negSucc 1778564160, Int.ofNat 8162973094, Int.negSucc 32584256787,
    Int.ofNat 73054805890, Int.negSucc 55391063451, Int.negSucc 119028102469, Int.ofNat 395404729746, Int.negSucc 543281809050, Int.ofNat 431741788884, Int.negSucc 206734857371, Int.ofNat 77519581357
],
  [
    Int.negSucc 63416053793694, Int.ofNat 45164183146097, Int.ofNat 81627865609203, Int.negSucc 85438902468806, Int.negSucc 6640501403761, Int.ofNat 54152981424931, Int.negSucc 22941826920818, Int.negSucc 13732759429570,
    Int.ofNat 14751207012204, Int.negSucc 1734073662101, Int.negSucc 3276391629734, Int.ofNat 1752834780845, Int.negSucc 181406474888, Int.negSucc 145791406048, Int.ofNat 74262890640, Int.negSucc 18222823105,
    Int.ofNat 3022919619, Int.ofNat 74172459, Int.ofNat 194128680, Int.negSucc 15667292, Int.negSucc 180953771, Int.negSucc 226791989, Int.negSucc 132911931, Int.ofNat 19141996,
    Int.ofNat 125887158, Int.ofNat 226586514, Int.ofNat 146656393, Int.negSucc 262427155, Int.negSucc 337670392, Int.ofNat 173793757, Int.ofNat 331981506, Int.negSucc 74594706,
    Int.negSucc 221476660, Int.negSucc 1405886, Int.ofNat 106733476, Int.ofNat 56461786, Int.negSucc 16587225, Int.negSucc 90583804, Int.negSucc 66164295, Int.ofNat 92015223,
    Int.ofNat 163234857, Int.negSucc 28375394, Int.negSucc 261956246, Int.negSucc 256136813, Int.ofNat 674458976, Int.negSucc 209112714, Int.negSucc 3173358234, Int.ofNat 30352066502,
    Int.negSucc 108121777547, Int.ofNat 178370052148, Int.negSucc 69172101689, Int.negSucc 295815786793, Int.ofNat 687907959745, Int.negSucc 781719327685, Int.ofNat 566420785582, Int.negSucc 340499498993
],
  [
    Int.ofNat 97541758097158, Int.negSucc 54638024233613, Int.negSucc 139609990620536, Int.ofNat 107426943282486, Int.ofNat 42036004776546, Int.negSucc 77031991633841, Int.ofNat 9209211987577, Int.ofNat 29407615144699,
    Int.negSucc 14165900343812, Int.negSucc 4323843406142, Int.ofNat 5665107367877, Int.negSucc 1316442292780, Int.negSucc 523179432279, Int.ofNat 445161786656, Int.negSucc 148991223600, Int.ofNat 30266175582,
    Int.negSucc 4047342260, Int.ofNat 297503140, Int.ofNat 49678433, Int.ofNat 87513434, Int.ofNat 53488542, Int.negSucc 16741790, Int.negSucc 72227010, Int.negSucc 32583146,
    Int.ofNat 40214096, Int.negSucc 25779704, Int.negSucc 51317256, Int.ofNat 113457194, Int.ofNat 79872782, Int.negSucc 144727307, Int.negSucc 79280970, Int.ofNat 111321563,
    Int.ofNat 57697090, Int.negSucc 48988154, Int.negSucc 40599160, Int.negSucc 14622629, Int.ofNat 31974641, Int.ofNat 75121557, Int.negSucc 15188112, Int.negSucc 141770218,
    Int.negSucc 46828675, Int.ofNat 209511860, Int.ofNat 208922813, Int.ofNat 115585353, Int.negSucc 2466944571, Int.ofNat 7751038339, Int.negSucc 18420064105, Int.ofNat 33623868,
    Int.ofNat 165235897910, Int.negSucc 523048670219, Int.ofNat 744449035461, Int.negSucc 304154595381, Int.negSucc 741077518597, Int.ofNat 1552271827552, Int.negSucc 1524176909467, Int.ofNat 1086308635089
]
]

def cd_HH_l2a_c5_fst_M : List (List Int) := cd_HH_l2a_c5_fst_p0 ++ cd_HH_l2a_c5_fst_p1 ++ cd_HH_l2a_c5_fst_p2 ++ cd_HH_l2a_c5_fst_p3 ++ cd_HH_l2a_c5_fst_p4 ++ cd_HH_l2a_c5_fst_p5 ++ cd_HH_l2a_c5_fst_p6
def cd_HH_l2a_c5_fst : List (List Int) × Nat := (cd_HH_l2a_c5_fst_M, 26461446560099258)

private def cd_HH_l2a_c5_snd_p0 : List (List Int) := [
  [
    Int.ofNat 1770749, Int.negSucc 3528065, Int.ofNat 3770217, Int.negSucc 4017579, Int.ofNat 4411902, Int.negSucc 4904894, Int.ofNat 5318116, Int.negSucc 5972584,
    Int.ofNat 6203637, Int.negSucc 6833425, Int.ofNat 6632234, Int.negSucc 6933650, Int.ofNat 6085151, Int.negSucc 5694172, Int.ofNat 4180201, Int.negSucc 2866744,
    Int.ofNat 1039363, Int.ofNat 965933, Int.negSucc 2379838, Int.ofNat 4144222, Int.negSucc 4399366, Int.ofNat 4612215, Int.negSucc 3571785, Int.ofNat 1753064,
    Int.negSucc 218796, Int.negSucc 2050048, Int.ofNat 2859662, Int.negSucc 2935724, Int.ofNat 2393798, Int.negSucc 253267, Int.negSucc 1074907, Int.ofNat 1878176,
    Int.negSucc 2276285, Int.ofNat 669144, Int.ofNat 825400, Int.negSucc 1127794, Int.ofNat 1443599, Int.negSucc 530334, Int.negSucc 1407326, Int.ofNat 1350607,
    Int.ofNat 418950, Int.negSucc 973571, Int.ofNat 106170, Int.ofNat 400343, Int.negSucc 149991, Int.negSucc 101365, Int.ofNat 70716, Int.ofNat 12997,
    Int.negSucc 21038, Int.ofNat 1129, Int.ofNat 4555, Int.negSucc 1267, Int.negSucc 670, Int.ofNat 618, Int.negSucc 209, Int.negSucc 170
],
  [
    Int.negSucc 3192208, Int.ofNat 6337450, Int.negSucc 6702248, Int.ofNat 7017562, Int.negSucc 7581536, Int.ofNat 8226699, Int.negSucc 8779854, Int.ofNat 9617393,
    Int.negSucc 9846145, Int.ofNat 10592812, Int.negSucc 10116785, Int.ofNat 10332904, Int.negSucc 8844209, Int.ofNat 8031141, Int.negSucc 5551074, Int.ofNat 3441847,
    Int.negSucc 584016, Int.negSucc 2394576, Int.ofNat 4444497, Int.negSucc 6867309, Int.ofNat 6959321, Int.negSucc 6946023, Int.ofNat 5001464, Int.negSucc 2025110,
    Int.negSucc 459154, Int.ofNat 3832458, Int.negSucc 4795913, Int.ofNat 4583714, Int.negSucc 3305320, Int.negSucc 232507, Int.ofNat 2277083, Int.negSucc 3343366,
    Int.ofNat 3464158, Int.negSucc 539668, Int.negSucc 1837133, Int.ofNat 2148019, Int.negSucc 2166429, Int.ofNat 188329, Int.ofNat 2680275, Int.negSucc 1871094,
    Int.negSucc 1145875, Int.ofNat 1605993, Int.ofNat 70065, Int.negSucc 758302, Int.ofNat 177567, Int.ofNat 230124, Int.negSucc 112092, Int.negSucc 43849,
    Int.ofNat 40009, Int.ofNat 3053, Int.negSucc 10344, Int.ofNat 1674, Int.ofNat 1886, Int.negSucc 1203, Int.ofNat 293, Int.ofNat 357
],
  [
    Int.ofNat 3666318, Int.negSucc 7306584, Int.ofNat 7811769, Int.negSucc 8331401, Int.ofNat 9156835, Int.negSucc 10190514, Int.ofNat 11059261, Int.negSucc 12431450,
    Int.ofNat 12924830, Int.negSucc 14246748, Int.ofNat 13842439, Int.negSucc 14479098, Int.ofNat 12725116, Int.negSucc 11914438, Int.ofNat 8766371, Int.negSucc 6025141,
    Int.ofNat 2210027, Int.ofNat 1982317, Int.negSucc 4950101, Int.ofNat 8644870, Int.negSucc 9199964, Int.ofNat 9654174, Int.negSucc 7490197, Int.ofNat 3691976,
    Int.negSucc 470770, Int.negSucc 4280647, Int.ofNat 5994223, Int.negSucc 6164898, Int.ofNat 5025571, Int.negSucc 543364, Int.negSucc 2258137, Int.ofNat 3957138,
    Int.negSucc 4782632, Int.ofNat 1408875, Int.ofNat 1739025, Int.negSucc 2392754, Int.ofNat 3037049, Int.negSucc 1090685, Int.negSucc 2969599, Int.ofNat 2828263,
    Int.ofNat 890661, Int.negSucc 2046210, Int.ofNat 219193, Int.ofNat 843751, Int.negSucc 315020, Int.negSucc 214310, Int.ofNat 149209, Int.ofNat 27618,
    Int.negSucc 44565, Int.ofNat 2381, Int.ofNat 9682, Int.negSucc 2693, Int.negSucc 1430, Int.ofNat 1309, Int.negSucc 435, Int.negSucc 360
],
  [
    Int.negSucc 3460701, Int.ofNat 6877612, Int.negSucc 7290446, Int.ofNat 7665986, Int.negSucc 8315692, Int.ofNat 9075455, Int.negSucc 9728024, Int.ofNat 10718160,
    Int.negSucc 11021977, Int.ofNat 11921237, Int.negSucc 11445172, Int.ofNat 11749624, Int.negSucc 10135937, Int.ofNat 9267010, Int.negSucc 6518598, Int.ofNat 4153813,
    Int.negSucc 935569, Int.negSucc 2459409, Int.ofNat 4827360, Int.negSucc 7638697, Int.ofNat 7842524, Int.negSucc 7911092, Int.ofNat 5800636, Int.negSucc 2476841,
    Int.negSucc 331165, Int.ofNat 4181723, Int.negSucc 5364973, Int.ofNat 5211576, Int.negSucc 3848554, Int.negSucc 107542, Int.ofNat 2457565, Int.negSucc 3727652,
    Int.ofNat 3956093, Int.negSucc 730649, Int.negSucc 1972315, Int.ofNat 2389369, Int.negSucc 2484060, Int.ofNat 321338, Int.ofNat 2950385, Int.negSucc 2162534,
    Int.negSucc 1202384, Int.ofNat 1802961, Int.ofNat 30319, Int.negSucc 832990, Int.ofNat 214659, Int.ofNat 246097, Int.negSucc 127765, Int.negSucc 44590,
    Int.ofNat 44241, Int.ofNat 2287, Int.negSucc 11128, Int.ofNat 2020, Int.ofNat 1968, Int.negSucc 1320, Int.ofNat 332, Int.ofNat 384
],
  [
    Int.ofNat 4000098, Int.negSucc 7976493, Int.ofNat 8537617, Int.negSucc 9124186, Int.ofNat 10048522, Int.negSucc 11210094, Int.ofNat 12193026, Int.negSucc 13734590,
    Int.ofNat 14313174, Int.negSucc 15801676, Int.ofNat 15393999, Int.negSucc 16120365, Int.ofNat 14215229, Int.negSucc 13326127, Int.ofNat 9856413, Int.negSucc 6807028,
    Int.ofNat 2560279, Int.ofNat 2120758, Int.negSucc 5467193, Int.ofNat 9607371, Int.negSucc 10284713, Int.ofNat 10813789, Int.negSucc 8424108, Int.ofNat 4191146,
    Int.negSucc 553512, Int.negSucc 4774669, Int.ofNat 6744148, Int.negSucc 6963537, Int.ofNat 5667574, Int.negSucc 638221, Int.negSucc 2560625, Int.ofNat 4511560,
    Int.negSucc 5408230, Int.ofNat 1595462, Int.ofNat 1987254, Int.negSucc 2776192, Int.ofNat 3445036, Int.negSucc 1159426, Int.negSucc 3400504, Int.ofNat 3169393,
    Int.ofNat 1042809, Int.negSucc 2317331, Int.ofNat 234060, Int.ofNat 963312, Int.negSucc 355249, Int.negSucc 247050, Int.ofNat 170549, Int.ofNat 32407,
    Int.negSucc 51510, Int.ofNat 2653, Int.ofNat 11304, Int.negSucc 3126, Int.negSucc 1688, Int.ofNat 1508, Int.negSucc 477, Int.negSucc 411
],
  [
    Int.negSucc 3926367, Int.ofNat 7815721, Int.negSucc 8314832, Int.ofNat 8800661, Int.negSucc 9605673, Int.ofNat 10574575, Int.negSucc 11408760, Int.ofNat 12677620,
    Int.negSucc 13121404, Int.ofNat 14300601, Int.negSucc 13831583, Int.ofNat 14301048, Int.negSucc 12470841, Int.ofNat 11506881, Int.negSucc 8282883, Int.ofNat 5461179,
    Int.negSucc 1597076, Int.negSucc 2548638, Int.ofNat 5493523, Int.negSucc 9010274, Int.ofNat 9426158, Int.negSucc 9650668, Int.ofNat 7251881, Int.negSucc 3308626,
    Int.negSucc 81165, Int.ofNat 4792665, Int.negSucc 6381157, Int.ofNat 6342752, Int.negSucc 4836227, Int.ofNat 133765, Int.ofNat 2769429, Int.negSucc 4412711,
    Int.ofNat 4843879, Int.negSucc 1086645, Int.negSucc 2204013, Int.ofNat 2819197, Int.negSucc 3058202, Int.ofNat 571309, Int.ofNat 3426933, Int.negSucc 2690697,
    Int.negSucc 1293864, Int.ofNat 2155195, Int.negSucc 46340, Int.negSucc 964445, Int.ofNat 282787, Int.ofNat 273240, Int.negSucc 156032, Int.negSucc 45370,
    Int.ofNat 51737, Int.ofNat 782, Int.negSucc 12475, Int.ofNat 2657, Int.ofNat 2099, Int.negSucc 1525, Int.ofNat 401, Int.ofNat 431
],
  [
    Int.ofNat 4413918, Int.negSucc 8807645, Int.ofNat 9438427, Int.negSucc 10109003, Int.ofNat 11157698, Int.negSucc 12478812, Int.ofNat 13606941, Int.negSucc 15358882,
    Int.ofNat 16048642, Int.negSucc 17742719, Int.ofNat 17337261, Int.negSucc 18171655, Int.ofNat 16083686, Int.negSucc 15091251, Int.ofNat 11221505, Int.negSucc 7781364,
    Int.ofNat 2989590, Int.ofNat 2306344, Int.negSucc 6137569, Int.ofNat 10834546, Int.negSucc 11671901, Int.ofNat 12288203, Int.negSucc 9605901, Int.ofNat 4816598,
    Int.negSucc 632898, Int.negSucc 5428800, Int.ofNat 7728161, Int.negSucc 8004218, Int.ofNat 6483049, Int.negSucc 741475, Int.negSucc 2983480, Int.ofNat 5263549,
    Int.negSucc 6221465, Int.ofNat 1817896, Int.ofNat 2340992, Int.negSucc 3313261, Int.ofNat 3977216, Int.negSucc 1201049, Int.negSucc 3996259, Int.ofNat 3596785,
    Int.ofNat 1272925, Int.negSucc 2676285, Int.ofNat 239343, Int.ofNat 1127903, Int.negSucc 405050, Int.negSucc 294283, Int.ofNat 199006, Int.ofNat 40026,
    Int.negSucc 61208, Int.ofNat 2784, Int.ofNat 13664, Int.negSucc 3701, Int.negSucc 2081, Int.ofNat 1786, Int.negSucc 527, Int.negSucc 484
],
  [
    Int.negSucc 4429750, Int.ofNat 8833241, Int.negSucc 9433678, Int.ofNat 10054533, Int.negSucc 11045440, Int.ofNat 12268527, Int.negSucc 13324132, Int.ofNat 14932363,
    Int.negSucc 15554236, Int.ofNat 17077376, Int.negSucc 16635597, Int.ofNat 17315271, Int.negSucc 15251944, Int.ofNat 14189941, Int.negSucc 10424096, Int.ofNat 7070854,
    Int.negSucc 2451547, Int.negSucc 2583789, Int.ofNat 6222127, Int.negSucc 10587414, Int.ofNat 11282116, Int.negSucc 11712610, Int.ofNat 8999249, Int.negSucc 4338997,
    Int.ofNat 262741, Int.ofNat 5471342, Int.negSucc 7564009, Int.ofNat 7684786, Int.negSucc 6029150, Int.ofNat 459543, Int.ofNat 3108183, Int.negSucc 5209980,
    Int.ofNat 5901296, Int.negSucc 1537576, Int.negSucc 2451821, Int.ofNat 3320497, Int.negSucc 3744821, Int.ofNat 889478, Int.ofNat 3970787, Int.negSucc 3323914,
    Int.negSucc 1379727, Int.ofNat 2567412, Int.negSucc 148620, Int.negSucc 1113656, Int.ofNat 366685, Int.ofNat 301849, Int.negSucc 189740, Int.negSucc 45055,
    Int.ofNat 60381, Int.negSucc 1295, Int.negSucc 13935, Int.ofNat 3446, Int.ofNat 2214, Int.negSucc 1758, Int.ofNat 482, Int.ofNat 482
]
]

private def cd_HH_l2a_c5_snd_p1 : List (List Int) := [
  [
    Int.ofNat 4680367, Int.negSucc 9344402, Int.ofNat 10020824, Int.negSucc 10748153, Int.ofNat 11881555, Int.negSucc 13307879, Int.ofNat 14539253, Int.negSucc 16427464,
    Int.ofNat 17203758, Int.negSucc 19027351, Int.ofNat 18640648, Int.negSucc 19535733, Int.ofNat 17342472, Int.negSucc 16266844, Int.ofNat 12136211, Int.negSucc 8420921,
    Int.ofNat 3251481, Int.ofNat 2464611, Int.negSucc 6649537, Int.ofNat 11717142, Int.negSucc 12680289, Int.ofNat 13337255, Int.negSucc 10431400, Int.ofNat 5236509,
    Int.negSucc 619881, Int.negSucc 5964349, Int.ofNat 8510284, Int.negSucc 8812387, Int.ofNat 7061080, Int.negSucc 768059, Int.negSucc 3387184, Int.ofNat 5925000,
    Int.negSucc 6848067, Int.ofNat 1936247, Int.ofNat 2695255, Int.negSucc 3828420, Int.ofNat 4392119, Int.negSucc 1107783, Int.negSucc 4549102, Int.ofNat 3884052,
    Int.ofNat 1535430, Int.negSucc 2970146, Int.ofNat 206392, Int.ofNat 1278940, Int.negSucc 436843, Int.negSucc 343014, Int.ofNat 222814, Int.ofNat 49579,
    Int.negSucc 70442, Int.ofNat 2297, Int.ofNat 16146, Int.negSucc 4173, Int.negSucc 2538, Int.ofNat 2053, Int.negSucc 552, Int.negSucc 555
],
  [
    Int.negSucc 4706721, Int.ofNat 9401370, Int.negSucc 10077124, Int.ofNat 10810445, Int.negSucc 11947390, Int.ofNat 13378223, Int.negSucc 14616779, Int.ofNat 16503666,
    Int.negSucc 17289015, Int.ofNat 19101129, Int.negSucc 18722640, Int.ofNat 19594540, Int.negSucc 17405758, Int.ofNat 16300355, Int.negSucc 12168834, Int.ofNat 8430849,
    Int.negSucc 3256129, Int.negSucc 2459227, Int.ofNat 6650686, Int.negSucc 11691994, Int.ofNat 12661150, Int.negSucc 13294424, Int.ofNat 10397608, Int.negSucc 5223933,
    Int.ofNat 624039, Int.ofNat 5900142, Int.negSucc 8432616, Int.ofNat 8724339, Int.negSucc 6993635, Int.ofNat 791326, Int.ofNat 3311252, Int.negSucc 5802973,
    Int.ofNat 6730194, Int.negSucc 1942812, Int.negSucc 2594667, Int.ofNat 3701578, Int.negSucc 4290163, Int.ofNat 1169012, Int.ofNat 4357860, Int.negSucc 3825076,
    Int.negSucc 1408070, Int.ofNat 2877560, Int.negSucc 247710, Int.negSucc 1218108, Int.ofNat 437524, Int.ofNat 317951, Int.negSucc 216491, Int.negSucc 42644,
    Int.ofNat 66778, Int.negSucc 3449, Int.negSucc 14859, Int.ofNat 4131, Int.ofNat 2239, Int.negSucc 1923, Int.ofNat 541, Int.ofNat 512
],
  [
    Int.ofNat 4491467, Int.negSucc 8969703, Int.ofNat 9617428, Int.negSucc 10315395, Int.ofNat 11406783, Int.negSucc 12770149, Int.ofNat 13964842, Int.negSucc 15763450,
    Int.ofNat 16533066, Int.negSucc 18259624, Int.ofNat 17921705, Int.negSucc 18746753, Int.ofNat 16671149, Int.negSucc 15597504, Int.ofNat 11637039, Int.negSucc 8031084,
    Int.ofNat 3030135, Int.ofNat 2481016, Int.negSucc 6567150, Int.ofNat 11424002, Int.negSucc 12382237, Int.ofNat 12960893, Int.negSucc 10090714, Int.ofNat 5012982,
    Int.negSucc 413992, Int.negSucc 5985549, Int.ofNat 8482771, Int.negSucc 8733986, Int.ofNat 6850180, Int.negSucc 617072, Int.negSucc 3559376, Int.ofNat 6080434,
    Int.negSucc 6774425, Int.ofNat 1772926, Int.ofNat 2885232, Int.negSucc 4057865, Int.ofNat 4357968, Int.negSucc 760864, Int.negSucc 4751773, Int.ofNat 3730209,
    Int.ofNat 1747453, Int.negSucc 2984883, Int.ofNat 104821, Int.ofNat 1330281, Int.negSucc 414457, Int.negSucc 372479, Int.ofNat 225447, Int.ofNat 58950,
    Int.negSucc 74405, Int.ofNat 685, Int.ofNat 17751, Int.negSucc 4206, Int.negSucc 2923, Int.ofNat 2170, Int.negSucc 510, Int.negSucc 589
],
  [
    Int.negSucc 4410308, Int.ofNat 8823715, Int.negSucc 9491030, Int.ofNat 10244414, Int.negSucc 11386482, Int.ofNat 12844766, Int.negSucc 14113231, Int.ofNat 16040155,
    Int.negSucc 16892753, Int.ofNat 18762510, Int.negSucc 18495416, Int.ofNat 19442967, Int.negSucc 17399581, Int.ofNat 16378330, Int.negSucc 12388605, Int.ofNat 8720515,
    Int.negSucc 3621849, Int.negSucc 2070193, Int.ofNat 6306000, Int.negSucc 11396092, Int.ofNat 12518956, Int.negSucc 13262962, Int.ofNat 10518522, Int.negSucc 5448916,
    Int.ofNat 860747, Int.ofNat 5664490, Int.negSucc 8328477, Int.ofNat 8742575, Int.negSucc 7105111, Int.ofNat 990150, Int.ofNat 3177185, Int.negSucc 5766039,
    Int.ofNat 6771707, Int.negSucc 2083021, Int.negSucc 2488040, Int.ofNat 3709887, Int.negSucc 4337564, Int.ofNat 1234934, Int.ofNat 4299170, Int.negSucc 3855235,
    Int.negSucc 1330131, Int.ofNat 2865329, Int.negSucc 292094, Int.negSucc 1197710, Int.ofNat 452379, Int.ofNat 305792, Int.negSucc 219084, Int.negSucc 37976,
    Int.ofNat 66550, Int.negSucc 4722, Int.negSucc 14509, Int.ofNat 4339, Int.ofNat 2113, Int.negSucc 1901, Int.ofNat 530, Int.ofNat 495
],
  [
    Int.ofNat 3551504, Int.negSucc 7091687, Int.ofNat 7591392, Int.negSucc 8123008, Int.ofNat 8967967, Int.negSucc 10002183, Int.ofNat 10932833, Int.negSucc 12286909,
    Int.ofNat 12895718, Int.negSucc 14174247, Int.ofNat 13928648, Int.negSucc 14491665, Int.ofNat 12890607, Int.negSucc 11976804, Int.ofNat 8886387, Int.negSucc 6026453,
    Int.ofNat 2089886, Int.ofNat 2202581, Int.negSucc 5441601, Int.ofNat 9161005, Int.negSucc 9902560, Int.ofNat 10238513, Int.negSucc 7859052, Int.ofNat 3776709,
    Int.ofNat 21039, Int.negSucc 5073772, Int.ofNat 7038274, Int.negSucc 7137411, Int.ofNat 5356091, Int.negSucc 236711, Int.negSucc 3242691, Int.ofNat 5283576,
    Int.negSucc 5510542, Int.ofNat 1197275, Int.ofNat 2700292, Int.negSucc 3695439, Int.ofNat 3557920, Int.negSucc 117798, Int.negSucc 4255513, Int.ofNat 2871076,
    Int.ofNat 1778620, Int.negSucc 2505203, Int.negSucc 71626, Int.ofNat 1185060, Int.negSucc 307810, Int.negSucc 355385, Int.ofNat 190285, Int.ofNat 63831,
    Int.negSucc 67559, Int.negSucc 2133, Int.ofNat 17154, Int.negSucc 3477, Int.negSucc 3019, Int.ofNat 1977, Int.negSucc 368, Int.negSucc 543
],
  [
    Int.negSucc 3225845, Int.ofNat 6466452, Int.negSucc 6984271, Int.ofNat 7591992, Int.negSucc 8495410, Int.ofNat 9661894, Int.negSucc 10687598, Int.ofNat 12231000,
    Int.negSucc 12963724, Int.ofNat 14474469, Int.negSucc 14365281, Int.ofNat 15163240, Int.negSucc 13683086, Int.ofNat 12937295, Int.negSucc 9914052, Int.ofNat 7073220,
    Int.negSucc 3108542, Int.negSucc 1361122, Int.ofNat 4755276, Int.negSucc 8802142, Int.ofNat 9821372, Int.negSucc 10480647, Int.ofNat 8410860, Int.negSucc 4466144,
    Int.ofNat 797253, Int.ofNat 4380692, Int.negSucc 6606166, Int.ofNat 7017685, Int.negSucc 5721925, Int.ofNat 888274, Int.ofNat 2526074, Int.negSucc 4683415,
    Int.ofNat 5462929, Int.negSucc 1717643, Int.negSucc 2006949, Int.ofNat 3099000, Int.negSucc 3526363, Int.ofNat 895852, Int.ofNat 3522292, Int.negSucc 3070309,
    Int.negSucc 1114788, Int.ofNat 2314855, Int.negSucc 221370, Int.negSucc 977715, Int.ofNat 365917, Int.ofNat 252487, Int.negSucc 180202, Int.negSucc 31884,
    Int.ofNat 55532, Int.negSucc 3926, Int.negSucc 12260, Int.ofNat 3667, Int.ofNat 1808, Int.negSucc 1580, Int.ofNat 403, Int.ofNat 405
],
  [
    Int.ofNat 1774395, Int.negSucc 3540123, Int.ofNat 3768646, Int.negSucc 3998152, Int.ofNat 4386649, Int.negSucc 4828517, Int.ofNat 5262107, Int.negSucc 5825197,
    Int.ofNat 6117240, Int.negSucc 6615251, Int.ofNat 6513673, Int.negSucc 6655100, Int.ofNat 5910863, Int.negSucc 5361405, Int.ofNat 3887370, Int.negSucc 2463558,
    Int.ofNat 546877, Int.ofNat 1471042, Int.negSucc 3069651, Int.ofNat 4719772, Int.negSucc 5044655, Int.ofNat 5024313, Int.negSucc 3679541, Int.ofNat 1563567,
    Int.ofNat 538432, Int.negSucc 3015170, Int.ofNat 3953531, Int.negSucc 3846587, Int.ofNat 2538431, Int.ofNat 268770, Int.negSucc 2231693, Int.ofNat 3296552,
    Int.negSucc 2934792, Int.ofNat 277920, Int.ofNat 1950489, Int.negSucc 2527729, Int.ofNat 1912813, Int.ofNat 652242, Int.negSucc 2830882, Int.ofNat 1298807,
    Int.ofNat 1464582, Int.negSucc 1448577, Int.negSucc 265915, Int.ofNat 781255, Int.negSucc 120947, Int.negSucc 265613, Int.ofNat 111068, Int.ofNat 57218,
    Int.negSucc 46092, Int.negSucc 5127, Int.ofNat 13062, Int.negSucc 1908, Int.negSucc 2541, Int.ofNat 1361, Int.negSucc 131, Int.negSucc 384
],
  [
    Int.negSucc 1115110, Int.ofNat 2248576, Int.negSucc 2460175, Int.ofNat 2730230, Int.negSucc 3118598, Int.ofNat 3626799, Int.negSucc 4093727, Int.ofNat 4767083,
    Int.negSucc 5149971, Int.ofNat 5819445, Int.negSucc 5889718, Int.ofNat 6268012, Int.negSucc 5782912, Int.ofNat 5510522, Int.negSucc 4347043, Int.ofNat 3172803,
    Int.negSucc 1518246, Int.negSucc 381644, Int.ofNat 1919024, Int.negSucc 3680532, Int.ofNat 4264478, Int.negSucc 4594935, Int.ofNat 3755588, Int.negSucc 2066235,
    Int.ofNat 348542, Int.ofNat 1957490, Int.negSucc 3064956, Int.ofNat 3305079, Int.negSucc 2621872, Int.ofNat 405357, Int.ofNat 1305188, Int.negSucc 2405251,
    Int.ofNat 2609387, Int.negSucc 752970, Int.negSucc 1111089, Int.ofNat 1762670, Int.negSucc 1727107, Int.ofNat 104437, Int.ofNat 1926595, Int.negSucc 1360114,
    Int.negSucc 746968, Int.ofNat 1152941, Int.negSucc 15613, Int.negSucc 531680, Int.ofNat 161833, Int.ofNat 153250, Int.negSucc 93201, Int.negSucc 24684,
    Int.ofNat 31988, Int.negSucc 561, Int.negSucc 7821, Int.ofNat 1937, Int.ofNat 1305, Int.negSucc 917, Int.ofNat 149, Int.ofNat 236
]
]

private def cd_HH_l2a_c5_snd_p2 : List (List Int) := [
  [
    Int.negSucc 474093, Int.ofNat 948631, Int.negSucc 1039336, Int.ofNat 1150947, Int.negSucc 1297303, Int.ofNat 1523141, Int.negSucc 1670434, Int.ofNat 1987750,
    Int.negSucc 2060746, Int.ofNat 2405820, Int.negSucc 2320913, Int.ofNat 2577866, Int.negSucc 2278446, Int.ofNat 2293669, Int.negSucc 1804209, Int.ofNat 1453865,
    Int.negSucc 914104, Int.ofNat 229918, Int.ofNat 156483, Int.negSucc 880288, Int.ofNat 998982, Int.negSucc 1296173, Int.ofNat 1232641, Int.negSucc 867922,
    Int.ofNat 752921, Int.negSucc 118775, Int.negSucc 136396, Int.ofNat 357497, Int.negSucc 779358, Int.ofNat 577611, Int.negSucc 552499, Int.ofNat 421155,
    Int.ofNat 315766, Int.negSucc 594740, Int.ofNat 608203, Int.negSucc 649512, Int.negSucc 167615, Int.ofNat 1098165, Int.negSucc 616207, Int.negSucc 516172,
    Int.ofNat 683991, Int.negSucc 30553, Int.negSucc 340886, Int.ofNat 160941, Int.ofNat 81761, Int.negSucc 95947, Int.ofNat 4632, Int.ofNat 31613,
    Int.negSucc 11807, Int.negSucc 5866, Int.ofNat 5068, Int.ofNat 74, Int.negSucc 1259, Int.ofNat 363, Int.ofNat 122, Int.negSucc 114
],
  [
    Int.ofNat 1384590, Int.negSucc 2755582, Int.ofNat 2926659, Int.negSucc 3095528, Int.ofNat 3363880, Int.negSucc 3703270, Int.ofNat 3966069, Int.negSucc 4413504,
    Int.ofNat 4521555, Int.negSucc 4943845, Int.ofNat 4722802, Int.negSucc 4909676, Int.ofNat 4229075, Int.negSucc 3937664, Int.ofNat 2828260, Int.negSucc 1917954,
    Int.ofNat 674405, Int.ofNat 678596, Int.negSucc 1546210, Int.ofNat 2709465, Int.negSucc 2778892, Int.ofNat 2912041, Int.negSucc 2248374, Int.ofNat 1102364,
    Int.negSucc 287627, Int.negSucc 1083778, Int.ofNat 1491714, Int.negSucc 1526116, Int.ofNat 1406943, Int.negSucc 273554, Int.negSucc 290839, Int.ofNat 624832,
    Int.negSucc 1121184, Int.ofNat 517511, Int.ofNat 87698, Int.negSucc 96631, Int.ofNat 646264, Int.negSucc 814063, Int.negSucc 230095, Int.ofNat 831920,
    Int.negSucc 207362, Int.negSucc 373864, Int.ofNat 230706, Int.ofNat 67690, Int.negSucc 103519, Int.ofNat 15266, Int.ofNat 23692, Int.negSucc 13169,
    Int.negSucc 718, Int.ofNat 3735, Int.negSucc 1396, Int.negSucc 456, Int.ofNat 521, Int.negSucc 0, Int.negSucc 160, Int.ofNat 5
],
  [
    Int.negSucc 2308195, Int.ofNat 4599682, Int.negSucc 4909751, Int.ofNat 5226767, Int.negSucc 5731810, Int.ofNat 6361365, Int.negSucc 6889424, Int.ofNat 7721288,
    Int.negSucc 8013082, Int.ofNat 8806684, Int.negSucc 8540625, Int.ofNat 8907050, Int.negSucc 7808361, Int.ofNat 7285944, Int.negSucc 5335386, Int.ofNat 3639226,
    Int.negSucc 1294523, Int.negSucc 1269317, Int.ofNat 3072264, Int.negSucc 5308573, Int.ofNat 5619978, Int.negSucc 5869830, Int.ofNat 4531384, Int.negSucc 2210134,
    Int.ofNat 262735, Int.ofNat 2603024, Int.negSucc 3614727, Int.ofNat 3694858, Int.negSucc 3010048, Int.ofNat 318449, Int.ofNat 1338289, Int.negSucc 2327786,
    Int.ofNat 2837060, Int.negSucc 846440, Int.negSucc 1004258, Int.ofNat 1361910, Int.negSucc 1782563, Int.ofNat 712668, Int.ofNat 1693356, Int.negSucc 1692516,
    Int.negSucc 468969, Int.ofNat 1193395, Int.negSucc 155329, Int.negSucc 479071, Int.ofNat 190599, Int.ofNat 116502, Int.negSucc 86449, Int.negSucc 13164,
    Int.ofNat 24796, Int.negSucc 1949, Int.negSucc 5121, Int.ofNat 1569, Int.ofNat 701, Int.negSucc 719, Int.ofNat 264, Int.ofNat 196
],
  [
    Int.ofNat 3094635, Int.negSucc 6181666, Int.ofNat 6619906, Int.negSucc 7097748, Int.ofNat 7831482, Int.negSucc 8763529, Int.ofNat 9554451, Int.negSucc 10782688,
    Int.ofNat 11266947, Int.negSucc 12445814, Int.ofNat 12164195, Int.negSucc 12733381, Int.ofNat 11279431, Int.negSucc 10571593, Int.ofNat 7884280, Int.negSucc 5482753,
    Int.ofNat 2168813, Int.ofNat 1498738, Int.negSucc 4135998, Int.ofNat 7369793, Int.negSucc 7952061, Int.ofNat 8382011, Int.negSucc 6590242, Int.ofNat 3355048,
    Int.negSucc 574540, Int.negSucc 3497569, Int.ofNat 5052028, Int.negSucc 5259495, Int.ofNat 4365246, Int.negSucc 641121, Int.negSucc 1754659, Int.ofNat 3221003,
    Int.negSucc 4017626, Int.ofNat 1337874, Int.ofNat 1275597, Int.negSucc 1865343, Int.ofNat 2518368, Int.negSucc 1125299, Int.negSucc 2230303, Int.ofNat 2408146,
    Int.ofNat 505949, Int.negSucc 1629194, Int.ofNat 293870, Int.ofNat 621822, Int.negSucc 286972, Int.negSucc 136772, Int.ofNat 121305, Int.ofNat 9315,
    Int.negSucc 32468, Int.ofNat 4825, Int.ofNat 6015, Int.negSucc 2399, Int.negSucc 656, Int.ofNat 909, Int.negSucc 360, Int.negSucc 232
],
  [
    Int.negSucc 2723195, Int.ofNat 5411724, Int.negSucc 5717172, Int.ofNat 5983366, Int.negSucc 6467378, Int.ofNat 7000056, Int.negSucc 7492843, Int.ofNat 8169122,
    Int.negSucc 8409390, Int.ofNat 8984575, Int.negSucc 8643813, Int.ofNat 8745564, Int.negSucc 7538553, Int.ofNat 6754223, Int.negSucc 4657590, Int.ofNat 2784230,
    Int.negSucc 284482, Int.negSucc 2282465, Int.ofNat 4152314, Int.negSucc 6173184, Int.ofNat 6309527, Int.negSucc 6178780, Int.ofNat 4364111, Int.negSucc 1663778,
    Int.negSucc 769528, Int.ofNat 3763024, Int.negSucc 4671554, Int.ofNat 4402241, Int.negSucc 2911701, Int.negSucc 447149, Int.ofNat 2534615, Int.negSucc 3587386,
    Int.ofNat 3297008, Int.negSucc 274552, Int.negSucc 2134019, Int.ofNat 2552582, Int.negSucc 2085456, Int.negSucc 439703, Int.ofNat 2993628, Int.negSucc 1566172,
    Int.negSucc 1491145, Int.ofNat 1602453, Int.ofNat 239427, Int.negSucc 832605, Int.ofNat 139294, Int.ofNat 275671, Int.negSucc 116131, Int.negSucc 58412,
    Int.ofNat 46516, Int.ofNat 5424, Int.negSucc 12959, Int.ofNat 1792, Int.ofNat 2504, Int.negSucc 1384, Int.ofNat 206, Int.ofNat 404
],
  [
    Int.ofNat 2790668, Int.negSucc 5572273, Int.ofNat 5961948, Int.negSucc 6376963, Int.ofNat 7033790, Int.negSucc 7841447, Int.ofNat 8560596, Int.negSucc 9617884,
    Int.ofNat 10079702, Int.negSucc 11077880, Int.ofNat 10867990, Int.negSucc 11308662, Int.ofNat 10042642, Int.negSucc 9334662, Int.ofNat 6920191, Int.negSucc 4701296,
    Int.ofNat 1651344, Int.ofNat 1677070, Int.negSucc 4163652, Int.ofNat 7047058, Int.negSucc 7601618, Int.ofNat 7872109, Int.negSucc 6055454, Int.ofNat 2926809,
    Int.negSucc 59673, Int.negSucc 3807644, Int.ofNat 5297211, Int.negSucc 5381980, Int.ofNat 4097549, Int.negSucc 240811, Int.negSucc 2349736, Int.ofNat 3871832,
    Int.negSucc 4138520, Int.ofNat 967704, Int.ofNat 1920875, Int.negSucc 2636764, Int.ofNat 2654314, Int.negSucc 259436, Int.negSucc 3048457, Int.ofNat 2206414,
    Int.ofNat 1203033, Int.negSucc 1846507, Int.ofNat 3995, Int.ofNat 848236, Int.negSucc 241259, Int.negSucc 245875, Int.ofNat 139675, Int.ofNat 41555,
    Int.negSucc 47771, Int.negSucc 519, Int.ofNat 11743, Int.negSucc 2579, Int.negSucc 1997, Int.ofNat 1389, Int.negSucc 292, Int.negSucc 379
],
  [
    Int.negSucc 1448348, Int.ofNat 2866485, Int.negSucc 2984766, Int.ofNat 3045575, Int.negSucc 3220844, Int.ofNat 3347646, Int.negSucc 3514524, Int.ofNat 3647606,
    Int.negSucc 3700393, Int.ofNat 3738780, Int.negSucc 3539946, Int.ofNat 3349251, Int.negSucc 2774162, Int.ofNat 2231240, Int.negSucc 1264055, Int.ofNat 357462,
    Int.ofNat 784591, Int.negSucc 1819799, Int.ofNat 2636508, Int.negSucc 3262662, Int.ofNat 3167760, Int.negSucc 2779894, Int.ofNat 1621769, Int.negSucc 189430,
    Int.negSucc 1239766, Int.ofNat 2576668, Int.negSucc 2861488, Int.ofNat 2444305, Int.negSucc 1106881, Int.negSucc 872449, Int.ofNat 2125951, Int.negSucc 2626375,
    Int.ofNat 1780558, Int.ofNat 404755, Int.negSucc 1911267, Int.ofNat 2150947, Int.negSucc 1145162, Int.negSucc 1243792, Int.ofNat 2438550, Int.negSucc 530738,
    Int.negSucc 1561906, Int.ofNat 1041172, Int.ofNat 464737, Int.negSucc 672197, Int.ofNat 10039, Int.ofNat 261916, Int.negSucc 75678, Int.negSucc 66277,
    Int.ofNat 39495, Int.ofNat 9115, Int.negSucc 12681, Int.ofNat 953, Int.ofNat 2722, Int.negSucc 1195, Int.ofNat 31, Int.ofNat 362
],
  [
    Int.ofNat 485497, Int.negSucc 958424, Int.ofNat 1001543, Int.negSucc 1017253, Int.ofNat 1085866, Int.negSucc 1120405, Int.ofNat 1198751, Int.negSucc 1231979,
    Int.ofNat 1287664, Int.negSucc 1284598, Int.ofNat 1264370, Int.negSucc 1175238, Int.ofNat 1012824, Int.negSucc 786695, Int.ofNat 436938, Int.negSucc 60405,
    Int.negSucc 432417, Int.ofNat 873393, Int.negSucc 1303690, Int.ofNat 1578687, Int.negSucc 1607110, Int.ofNat 1415013, Int.negSucc 827545, Int.ofNat 92059,
    Int.ofNat 778056, Int.negSucc 1527930, Int.ofNat 1765857, Int.negSucc 1565698, Int.ofNat 671502, Int.ofNat 563753, Int.negSucc 1466064, Int.ofNat 1890597,
    Int.negSucc 1229334, Int.negSucc 302366, Int.ofNat 1407426, Int.negSucc 1701603, Int.ofNat 856259, Int.ofNat 1099493, Int.negSucc 1911201, Int.ofNat 304371,
    Int.ofNat 1274878, Int.negSucc 781054, Int.negSucc 403390, Int.ofNat 533041, Int.ofNat 4214, Int.negSucc 215071, Int.ofNat 59700, Int.ofNat 55935,
    Int.negSucc 32885, Int.negSucc 7867, Int.ofNat 10833, Int.negSucc 805, Int.negSucc 2361, Int.ofNat 1012, Int.ofNat 5, Int.negSucc 303
]
]

private def cd_HH_l2a_c5_snd_p3 : List (List Int) := [
  [
    Int.ofNat 498938, Int.negSucc 987872, Int.ofNat 1035267, Int.negSucc 1071374, Int.ofNat 1135188, Int.negSucc 1213713, Int.ofNat 1259557, Int.negSucc 1362055,
    Int.ofNat 1344042, Int.negSucc 1434054, Int.ofNat 1306282, Int.negSucc 1330539, Int.ofNat 1073007, Int.negSucc 975793, Int.ofNat 629135, Int.negSucc 387106,
    Int.ofNat 68016, Int.ofNat 261341, Int.negSucc 408359, Int.ofNat 666743, Int.negSucc 590028, Int.ofNat 597635, Int.negSucc 426808, Int.ofNat 172788,
    Int.negSucc 99557, Int.negSucc 149185, Int.ofNat 141776, Int.negSucc 116651, Int.ofNat 207256, Int.negSucc 78361, Int.ofNat 138189, Int.negSucc 189550,
    Int.negSucc 44349, Int.ofNat 131473, Int.negSucc 207579, Int.ofNat 337375, Int.negSucc 23637, Int.negSucc 433208, Int.ofNat 309480, Int.ofNat 159605,
    Int.negSucc 290688, Int.ofNat 52386, Int.ofNat 129510, Int.negSucc 84041, Int.negSucc 22884, Int.ofNat 44328, Int.negSucc 7467, Int.negSucc 13432,
    Int.ofNat 6824, Int.ofNat 2107, Int.negSucc 2582, Int.ofNat 156, Int.ofNat 600, Int.negSucc 210, Int.negSucc 53, Int.ofNat 58
],
  [
    Int.negSucc 1790725, Int.ofNat 3578468, Int.negSucc 3829665, Int.ofNat 4107947, Int.negSucc 4526784, Int.ofNat 5068511, Int.negSucc 5514361, Int.ofNat 6227991,
    Int.negSucc 6489181, Int.ofNat 7175456, Int.negSucc 6990183, Int.ofNat 7327967, Int.negSucc 6473398, Int.ofNat 6082862, Int.negSucc 4543249, Int.ofNat 3190046,
    Int.negSucc 1329929, Int.negSucc 740899, Int.ofNat 2187054, Int.negSucc 4018596, Int.ofNat 4324473, Int.negSucc 4599336, Int.ofNat 3661060, Int.negSucc 1918618,
    Int.ofNat 504542, Int.ofNat 1693917, Int.negSucc 2519516, Int.ofNat 2666220, Int.negSucc 2366461, Int.ofNat 500988, Int.ofNat 643214, Int.negSucc 1360233,
    Int.ofNat 2001837, Int.negSucc 851583, Int.negSucc 357939, Int.ofNat 591506, Int.negSucc 1215463, Int.ofNat 983569, Int.ofNat 742408, Int.negSucc 1322854,
    Int.ofNat 81302, Int.ofNat 723338, Int.negSucc 292309, Int.negSucc 205032, Int.ofNat 169145, Int.ofNat 15370, Int.negSucc 52828, Int.ofNat 11471,
    Int.ofNat 8926, Int.negSucc 5196, Int.negSucc 182, Int.ofNat 1143, Int.negSucc 346, Int.negSucc 218, Int.ofNat 215, Int.ofNat 42
],
  [
    Int.ofNat 1531619, Int.negSucc 3016152, Int.ofNat 3096860, Int.negSucc 3083179, Int.ofNat 3170077, Int.negSucc 3163513, Int.ofNat 3199150, Int.negSucc 3147859,
    Int.ofNat 3046797, Int.negSucc 2878627, Int.ofNat 2545055, Int.negSucc 2186756, Int.ofNat 1561518, Int.negSucc 981408, Int.ofNat 120515, Int.ofNat 606137,
    Int.negSucc 1455256, Int.ofNat 2089920, Int.negSucc 2505902, Int.ofNat 2677621, Int.negSucc 2290286, Int.ofNat 1715220, Int.negSucc 620690, Int.negSucc 498772,
    Int.ofNat 1490489, Int.negSucc 2243370, Int.ofNat 2120695, Int.negSucc 1530576, Int.ofNat 336802, Int.ofNat 1102428, Int.negSucc 1803931, Int.ofNat 1894939,
    Int.negSucc 996384, Int.negSucc 676963, Int.ofNat 1586298, Int.negSucc 1513030, Int.ofNat 582301, Int.ofNat 1174199, Int.negSucc 1778595, Int.ofNat 152218,
    Int.ofNat 1273278, Int.negSucc 675801, Int.negSucc 445444, Int.ofNat 488906, Int.ofNat 38252, Int.negSucc 204296, Int.ofNat 43175, Int.ofNat 55760,
    Int.negSucc 27217, Int.negSucc 9029, Int.ofNat 9440, Int.negSucc 210, Int.negSucc 2139, Int.ofNat 837, Int.negSucc 8, Int.negSucc 273
],
  [
    Int.negSucc 1641106, Int.ofNat 3249897, Int.negSucc 3408984, Int.ofNat 3514709, Int.negSucc 3755677, Int.ofNat 3976662, Int.negSucc 4212733, Int.ofNat 4481069,
    Int.negSucc 4575647, Int.ofNat 4763974, Int.negSucc 4541866, Int.ofNat 4464380, Int.negSucc 3769092, Int.ofNat 3230462, Int.negSucc 2043625, Int.ofNat 969739,
    Int.ofNat 441272, Int.negSucc 1805843, Int.ofNat 2841278, Int.negSucc 3815065, Int.ofNat 3791480, Int.negSucc 3522549, Int.ofNat 2268085, Int.negSucc 584210,
    Int.negSucc 1032724, Int.ofNat 2770241, Int.negSucc 3220680, Int.ofNat 2884885, Int.negSucc 1574395, Int.negSucc 718918, Int.ofNat 2166415, Int.negSucc 2829211,
    Int.ofNat 2176544, Int.ofNat 202832, Int.negSucc 1941824, Int.ofNat 2246824, Int.negSucc 1416803, Int.negSucc 1018043, Int.ofNat 2611116, Int.negSucc 821055,
    Int.negSucc 1564987, Int.ofNat 1208702, Int.ofNat 415030, Int.negSucc 728828, Int.ofNat 42985, Int.ofNat 272472, Int.negSucc 87671, Int.negSucc 66475,
    Int.ofNat 42371, Int.ofNat 8609, Int.negSucc 13180, Int.ofNat 1167, Int.ofNat 2775, Int.negSucc 1293, Int.ofNat 83, Int.ofNat 390
],
  [
    Int.ofNat 1001986, Int.negSucc 1987891, Int.ofNat 2091453, Int.negSucc 2168503, Int.ofNat 2333334, Int.negSucc 2488099, Int.ofNat 2661452, Int.negSucc 2849337,
    Int.ofNat 2944774, Int.negSucc 3081435, Int.ofNat 2982439, Int.negSucc 2943146, Int.ofNat 2536118, Int.negSucc 2187250, Int.ofNat 1438292, Int.negSucc 724736,
    Int.negSucc 214844, Int.ofNat 1135073, Int.negSucc 1874849, Int.ofNat 2545190, Int.negSucc 2594110, Int.ofNat 2430149, Int.negSucc 1601695, Int.ofNat 462865,
    Int.ofNat 693782, Int.negSucc 1902387, Int.ofNat 2273047, Int.negSucc 2072292, Int.ofNat 1133245, Int.ofNat 471237, Int.negSucc 1551641, Int.ofNat 2070508,
    Int.negSucc 1575077, Int.negSucc 127219, Int.ofNat 1407952, Int.negSucc 1690107, Int.ofNat 1039355, Int.ofNat 798258, Int.negSucc 1920232, Int.ofNat 568809,
    Int.ofNat 1156318, Int.negSucc 875241, Int.negSucc 308424, Int.ofNat 533324, Int.negSucc 31674, Int.negSucc 200190, Int.ofNat 65394, Int.ofNat 48707,
    Int.negSucc 31687, Int.negSucc 6132, Int.ofNat 9839, Int.negSucc 943, Int.negSucc 2062, Int.ofNat 960, Int.negSucc 45, Int.negSucc 284
],
  [
    Int.ofNat 348348, Int.negSucc 711940, Int.ofNat 794303, Int.negSucc 923590, Int.ofNat 1072311, Int.negSucc 1315284, Int.ofNat 1480686, Int.negSucc 1811315,
    Int.ofNat 1923244, Int.negSucc 2275690, Int.ofNat 2253511, Int.negSucc 2513596, Int.ofNat 2297515, Int.negSucc 2320201, Int.ofNat 1920339, Int.negSucc 1595643,
    Int.ofNat 1123406, Int.negSucc 488702, Int.ofNat 111269, Int.ofNat 566866, Int.negSucc 759050, Int.ofNat 1083439, Int.negSucc 1155363, Int.ofNat 938420,
    Int.negSucc 938365, Int.ofNat 472283, Int.negSucc 204884, Int.negSucc 71068, Int.ofNat 654121, Int.negSucc 757735, Int.ofNat 878720, Int.negSucc 822827,
    Int.negSucc 20934, Int.ofNat 697195, Int.negSucc 958787, Int.ofNat 1023223, Int.negSucc 63414, Int.negSucc 1338730, Int.ofNat 1146129, Int.ofNat 403938,
    Int.negSucc 1055051, Int.ofNat 265171, Int.ofNat 469045, Int.negSucc 322963, Int.negSucc 90049, Int.ofNat 164021, Int.negSucc 19808, Int.negSucc 50691,
    Int.ofNat 21224, Int.ofNat 9115, Int.negSucc 8426, Int.negSucc 17, Int.ofNat 2043, Int.negSucc 688, Int.negSucc 100, Int.ofNat 222
],
  [
    Int.negSucc 420110, Int.ofNat 794410, Int.negSucc 705212, Int.ofNat 504788, Int.negSucc 300783, Int.negSucc 69360, Int.ofNat 359949, Int.negSucc 892872,
    Int.ofNat 1219981, Int.negSucc 1855626, Int.ofNat 2135358, Int.negSucc 2727330, Int.ofNat 2844980, Int.negSucc 3156408, Int.ofNat 2999365, Int.negSucc 2777785,
    Int.ofNat 2300153, Int.negSucc 1463757, Int.ofNat 755717, Int.ofNat 385605, Int.negSucc 1074671, Int.ofNat 1818088, Int.negSucc 2142748, Int.ofNat 1883227,
    Int.negSucc 1569993, Int.ofNat 552800, Int.ofNat 295177, Int.negSucc 967991, Int.ofNat 1579009, Int.negSucc 1244490, Int.ofNat 707135, Int.negSucc 42190,
    Int.negSucc 969265, Int.ofNat 1137691, Int.negSucc 653536, Int.ofNat 189555, Int.ofNat 706908, Int.negSucc 1220797, Int.ofNat 249857, Int.ofNat 879204,
    Int.negSucc 632936, Int.negSucc 226047, Int.ofNat 418550, Int.negSucc 60208, Int.negSucc 149222, Int.ofNat 74778, Int.ofNat 26037, Int.negSucc 32218,
    Int.ofNat 2413, Int.ofNat 8184, Int.negSucc 3077, Int.negSucc 1068, Int.ofNat 1007, Int.negSucc 104, Int.negSucc 122, Int.ofNat 71
],
  [
    Int.ofNat 1027902, Int.negSucc 2008503, Int.ofNat 2033856, Int.negSucc 1958153, Int.ofNat 1953913, Int.negSucc 1831524, Int.ofNat 1775808, Int.negSucc 1581094,
    Int.ofNat 1440514, Int.negSucc 1150544, Int.ofNat 889552, Int.negSucc 501467, Int.ofNat 104539, Int.ofNat 341655, Int.negSucc 832158, Int.ofNat 1234492,
    Int.negSucc 1674925, Int.ofNat 1874348, Int.negSucc 2014202, Int.ofNat 1846632, Int.negSucc 1443240, Int.ofNat 855501, Int.ofNat 41323, Int.negSucc 828145,
    Int.ofNat 1607123, Int.negSucc 2012502, Int.ofNat 1793175, Int.negSucc 1206830, Int.negSucc 6669, Int.ofNat 1232830, Int.negSucc 1860976, Int.ofNat 1928317,
    Int.negSucc 834198, Int.negSucc 860699, Int.ofNat 1743547, Int.negSucc 1725458, Int.ofNat 542167, Int.ofNat 1572360, Int.negSucc 2033981, Int.negSucc 33405,
    Int.ofNat 1561076, Int.negSucc 706096, Int.negSucc 591519, Int.ofNat 568383, Int.ofNat 72770, Int.negSucc 250990, Int.ofNat 46462, Int.ofNat 71402,
    Int.negSucc 33258, Int.negSucc 12037, Int.ofNat 12057, Int.negSucc 166, Int.negSucc 2802, Int.ofNat 1051, Int.ofNat 32, Int.negSucc 343
]
]

private def cd_HH_l2a_c5_snd_p4 : List (List Int) := [
  [
    Int.negSucc 1296355, Int.ofNat 2579919, Int.negSucc 2746398, Int.ofNat 2903363, Int.negSucc 3177725, Int.ofNat 3489145, Int.negSucc 3786396, Int.ofNat 4190480,
    Int.negSucc 4375416, Int.ofNat 4741801, Int.negSucc 4635488, Int.ofNat 4756034, Int.negSucc 4187220, Int.ofNat 3817796, Int.negSucc 2737299, Int.ofNat 1735252,
    Int.negSucc 363164, Int.negSucc 1083460, Int.ofNat 2199179, Int.negSucc 3402273, Int.ofNat 3597941, Int.negSucc 3602958, Int.ofNat 2631288, Int.negSucc 1105359,
    Int.negSucc 370087, Int.ofNat 2176329, Int.negSucc 2826562, Int.ofNat 2752382, Int.negSucc 1842845, Int.negSucc 205416, Int.ofNat 1593995, Int.negSucc 2358175,
    Int.ofNat 2141510, Int.negSucc 199637, Int.negSucc 1411818, Int.ofNat 1806259, Int.negSucc 1410738, Int.negSucc 438367, Int.ofNat 2087741, Int.negSucc 978176,
    Int.negSucc 1088561, Int.ofNat 1080417, Int.ofNat 204231, Int.negSucc 584704, Int.ofNat 85635, Int.ofNat 200735, Int.negSucc 81270, Int.negSucc 44219,
    Int.ofNat 34194, Int.ofNat 4383, Int.negSucc 9842, Int.ofNat 1315, Int.ofNat 1949, Int.negSucc 1030, Int.ofNat 111, Int.ofNat 298
],
  [
    Int.ofNat 139849, Int.negSucc 270602, Int.ofNat 278014, Int.negSucc 263938, Int.ofNat 272926, Int.negSucc 250920, Int.ofNat 263495, Int.negSucc 230348,
    Int.ofNat 244191, Int.negSucc 195783, Int.ofNat 199387, Int.negSucc 130301, Int.ofNat 99917, Int.negSucc 4967, Int.negSucc 88214, Int.ofNat 206625,
    Int.negSucc 367067, Int.ofNat 483023, Int.negSucc 642095, Int.ofNat 686883, Int.negSucc 685575, Int.ofNat 557590, Int.negSucc 259701, Int.negSucc 77009,
    Int.ofNat 528835, Int.negSucc 862393, Int.ofNat 961991, Int.negSucc 833267, Int.ofNat 279114, Int.ofNat 402398, Int.negSucc 917720, Int.ofNat 1159578,
    Int.negSucc 686510, Int.negSucc 257910, Int.ofNat 916292, Int.negSucc 1104654, Int.ofNat 503021, Int.ofNat 809445, Int.negSucc 1254544, Int.ofNat 119157,
    Int.ofNat 880916, Int.negSucc 486651, Int.negSucc 299558, Int.ofNat 353472, Int.ofNat 15808, Int.negSucc 148060, Int.ofNat 37210, Int.ofNat 39869,
    Int.negSucc 22114, Int.negSucc 5947, Int.ofNat 7530, Int.negSucc 455, Int.negSucc 1678, Int.ofNat 692, Int.ofNat 16, Int.negSucc 210
],
  [
    Int.ofNat 77877, Int.negSucc 111280, Int.negSucc 27042, Int.ofNat 280421, Int.negSucc 565957, Int.ofNat 1040347, Int.negSucc 1418086, Int.ofNat 2089471,
    Int.negSucc 2468744, Int.ofNat 3238977, Int.negSucc 3484996, Int.ofNat 4145190, Int.negSucc 4098752, Int.ofNat 4336679, Int.negSucc 3879585, Int.ofNat 3394263,
    Int.negSucc 2549140, Int.ofNat 1304046, Int.negSucc 305512, Int.negSucc 1200653, Int.ofNat 1952993, Int.negSucc 2750298, Int.ofNat 2879069, Int.negSucc 2261435,
    Int.ofNat 1645367, Int.negSucc 171534, Int.negSucc 849093, Int.ofNat 1548910, Int.negSucc 2070056, Int.ofNat 1321763, Int.negSucc 521928, Int.negSucc 307005,
    Int.ofNat 1418593, Int.negSucc 1292246, Int.ofNat 518803, Int.ofNat 9295, Int.negSucc 990464, Int.ofNat 1358454, Int.negSucc 4352, Int.negSucc 1154266,
    Int.ofNat 580123, Int.ofNat 409458, Int.negSucc 452983, Int.negSucc 9226, Int.ofNat 181596, Int.negSucc 59596, Int.negSucc 39561, Int.ofNat 31179,
    Int.ofNat 1180, Int.negSucc 8705, Int.ofNat 2411, Int.ofNat 1330, Int.negSucc 933, Int.ofNat 1, Int.ofNat 164, Int.negSucc 44
],
  [
    Int.negSucc 290514, Int.ofNat 515280, Int.negSucc 383897, Int.ofNat 91338, Int.ofNat 196988, Int.negSucc 730060, Int.ofNat 1116007, Int.negSucc 1865235,
    Int.ofNat 2257530, Int.negSucc 3122806, Int.ofNat 3395819, Int.negSucc 4166166, Int.ofNat 4184247, Int.negSucc 4546830, Int.ofNat 4222230, Int.negSucc 3872496,
    Int.ofNat 3228589, Int.negSucc 2104758, Int.ofNat 1283292, Int.ofNat 195964, Int.negSucc 1005274, Int.ofNat 2006745, Int.negSucc 2597932, Int.ofNat 2476123,
    Int.negSucc 2505605, Int.ofNat 1517731, Int.negSucc 598335, Int.negSucc 318500, Int.ofNat 1691766, Int.negSucc 2002875, Int.ofNat 1961774, Int.negSucc 1485625,
    Int.negSucc 365331, Int.ofNat 1739084, Int.negSucc 1979456, Int.ofNat 1715646, Int.ofNat 202195, Int.negSucc 2651476, Int.ofNat 2022724, Int.ofNat 969100,
    Int.negSucc 2017361, Int.ofNat 375565, Int.ofNat 951922, Int.negSucc 566942, Int.negSucc 214109, Int.ofNat 303451, Int.negSucc 18894, Int.negSucc 97813,
    Int.ofNat 34563, Int.ofNat 19002, Int.negSucc 14768, Int.negSucc 708, Int.ofNat 3723, Int.negSucc 1141, Int.negSucc 181, Int.ofNat 398
],
  [
    Int.ofNat 1478512, Int.negSucc 2978875, Int.ofNat 3299382, Int.negSucc 3707929, Int.ofNat 4282331, Int.negSucc 5071918, Int.ofNat 5747989, Int.negSucc 6825733,
    Int.ofNat 7361385, Int.negSucc 8487404, Int.ofNat 8553420, Int.negSucc 9297101, Int.ofNat 8558305, Int.negSucc 8353347, Int.ofNat 6662014, Int.negSucc 5069270,
    Int.ofNat 2719606, Int.ofNat 78108, Int.negSucc 2236094, Int.ofNat 4993014, Int.negSucc 5861410, Int.ofNat 6598732, Int.negSucc 5604640, Int.ofNat 3303594,
    Int.negSucc 1114293, Int.negSucc 2278160, Int.ofNat 3911004, Int.negSucc 4459597, Int.ofNat 3961864, Int.negSucc 987573, Int.negSucc 1246481, Int.ofNat 2828158,
    Int.negSucc 3666412, Int.ofNat 1422978, Int.ofNat 1039199, Int.negSucc 1916368, Int.ofNat 2458679, Int.negSucc 859883, Int.negSucc 2240988, Int.ofNat 2176050,
    Int.ofNat 616873, Int.negSucc 1562051, Int.ofNat 211820, Int.ofNat 640408, Int.negSucc 263974, Int.negSucc 159934, Int.ofNat 124150, Int.ofNat 18304,
    Int.negSucc 37500, Int.ofNat 3333, Int.ofNat 8202, Int.negSucc 2602, Int.negSucc 1200, Int.ofNat 1101, Int.negSucc 290, Int.negSucc 281
],
  [
    Int.negSucc 802930, Int.ofNat 1669453, Int.negSucc 1970214, Int.ofNat 2446659, Int.negSucc 3025463, Int.ofNat 3917702, Int.negSucc 4631776, Int.ofNat 5857854,
    Int.negSucc 6482561, Int.ofNat 7811644, Int.negSucc 8041972, Int.ofNat 9044245, Int.negSucc 8566979, Int.ofNat 8659897, Int.negSucc 7322153, Int.ofNat 6020545,
    Int.negSucc 4038353, Int.ofNat 1434307, Int.ofNat 536235, Int.negSucc 3338238, Int.ofNat 4462058, Int.negSucc 5623584, Int.ofNat 5409812, Int.negSucc 3863430,
    Int.ofNat 2511977, Int.ofNat 306950, Int.negSucc 1981499, Int.ofNat 2971822, Int.negSucc 3670682, Int.ofNat 2086839, Int.negSucc 703863, Int.negSucc 586581,
    Int.ofNat 2470629, Int.negSucc 2163082, Int.ofNat 877109, Int.negSucc 173562, Int.negSucc 1599524, Int.ofNat 2544855, Int.negSucc 243950, Int.negSucc 2030039,
    Int.ofNat 1203782, Int.ofNat 625889, Int.negSucc 867121, Int.ofNat 66848, Int.ofNat 322885, Int.negSucc 144156, Int.negSucc 58158, Int.ofNat 66289,
    Int.negSucc 5196, Int.negSucc 16986, Int.ofNat 6859, Int.ofNat 2092, Int.negSucc 2247, Int.ofNat 263, Int.ofNat 309, Int.negSucc 153
],
  [
    Int.negSucc 1286084, Int.ofNat 2568949, Int.negSucc 2779572, Int.ofNat 3010672, Int.negSucc 3368836, Int.ofNat 3825316, Int.negSucc 4226042, Int.ofNat 4841389,
    Int.negSucc 5119917, Int.ofNat 5735962, Int.negSucc 5674247, Int.ofNat 6019517, Int.negSucc 5406621, Int.ofNat 5138400, Int.negSucc 3905039, Int.ofNat 2780435,
    Int.negSucc 1168606, Int.negSucc 646974, Int.ofNat 2022226, Int.negSucc 3696497, Int.ofNat 4089178, Int.negSucc 4368980, Int.ofNat 3469938, Int.negSucc 1793503,
    Int.ofNat 221434, Int.ofNat 2010145, Int.negSucc 2936366, Int.ofNat 3093856, Int.negSucc 2449307, Int.ofNat 247327, Int.ofNat 1288959, Int.negSucc 2265671,
    Int.ofNat 2495326, Int.negSucc 633156, Int.negSucc 1120135, Int.ofNat 1626831, Int.negSucc 1662254, Int.ofNat 129745, Int.ofNat 1930223, Int.negSucc 1348757,
    Int.negSucc 799685, Int.ofNat 1159985, Int.ofNat 28178, Int.negSucc 549686, Int.ofNat 142774, Int.ofNat 166620, Int.negSucc 88570, Int.negSucc 30731,
    Int.ofNat 31844, Int.ofNat 1316, Int.negSucc 8249, Int.ofNat 1604, Int.ofNat 1489, Int.negSucc 959, Int.ofNat 178, Int.ofNat 267
],
  [
    Int.ofNat 1259054, Int.negSucc 2551099, Int.ofNat 2839569, Int.negSucc 3235332, Int.ofNat 3762376, Int.negSucc 4514752, Int.ofNat 5138731, Int.negSucc 6160327,
    Int.ofNat 6658903, Int.negSucc 7727459, Int.ofNat 7803551, Int.negSucc 8524463, Int.ofNat 7883371, Int.negSucc 7742999, Int.ofNat 6265897, Int.negSucc 4870030,
    Int.ofNat 2827620, Int.negSucc 339588, Int.negSucc 1538400, Int.ofNat 4022574, Int.negSucc 4843690, Int.ofNat 5606665, Int.negSucc 4942478, Int.ofNat 3111847,
    Int.negSucc 1460899, Int.negSucc 1346118, Int.ofNat 2771655, Int.negSucc 3376292, Int.ofNat 3375587, Int.negSucc 1263452, Int.negSucc 347671, Int.ofNat 1578313,
    Int.negSucc 2728353, Int.ofNat 1530604, Int.ofNat 133571, Int.negSucc 778434, Int.ofNat 1773814, Int.negSucc 1490028, Int.negSucc 887660, Int.ofNat 1854487,
    Int.negSucc 254767, Int.negSucc 964531, Int.ofNat 474844, Int.ofNat 250673, Int.negSucc 257661, Int.negSucc 5241, Int.ofNat 79196, Int.negSucc 21740,
    Int.negSucc 13554, Int.ofNat 9008, Int.ofNat 339, Int.negSucc 2020, Int.ofNat 520, Int.ofNat 339, Int.negSucc 267, Int.negSucc 49
]
]

private def cd_HH_l2a_c5_snd_p5 : List (List Int) := [
  [
    Int.ofNat 399533, Int.negSucc 790582, Int.ofNat 838651, Int.negSucc 875558, Int.ofNat 948872, Int.negSucc 1028169, Int.ofNat 1101334, Int.negSucc 1207205,
    Int.ofNat 1241298, Int.negSucc 1338911, Int.ofNat 1284515, Int.negSucc 1316851, Int.ofNat 1130024, Int.negSucc 1028412, Int.ofNat 703570, Int.negSucc 425420,
    Int.ofNat 34685, Int.ofNat 370614, Int.negSucc 667303, Int.ofNat 1005739, Int.negSucc 1028614, Int.ofNat 1023251, Int.negSucc 723554, Int.ofNat 272856,
    Int.ofNat 143294, Int.negSucc 672778, Int.ofNat 835153, Int.negSucc 798700, Int.ofNat 523699, Int.ofNat 101826, Int.negSucc 497879, Int.ofNat 713859,
    Int.negSucc 641800, Int.ofNat 28754, Int.ofNat 455116, Int.negSucc 555295, Int.ofNat 431280, Int.ofNat 157758, Int.negSucc 677963, Int.ofNat 295726,
    Int.ofNat 374386, Int.negSucc 345804, Int.negSucc 83481, Int.ofNat 194382, Int.negSucc 20848, Int.negSucc 69599, Int.ofNat 25022, Int.ofNat 16364,
    Int.negSucc 11230, Int.negSucc 1993, Int.ofNat 3394, Int.negSucc 344, Int.negSucc 703, Int.ofNat 351, Int.negSucc 38, Int.negSucc 106
],
  [
    Int.negSucc 858622, Int.ofNat 1727698, Int.negSucc 1891233, Int.ofNat 2097887, Int.negSucc 2387922, Int.ofNat 2784811, Int.negSucc 3119127, Int.ofNat 3654201,
    Int.negSucc 3904390, Int.ofNat 4451460, Int.negSucc 4448140, Int.ofNat 4788818, Int.negSucc 4368243, Int.ofNat 4224808, Int.negSucc 3330671, Int.ofNat 2500602,
    Int.negSucc 1307392, Int.negSucc 95477, Int.ofNat 1146580, Int.negSucc 2492861, Int.ofNat 2878406, Int.negSucc 3212833, Int.ofNat 2713711, Int.negSucc 1589085,
    Int.ofNat 574175, Int.ofNat 1030484, Int.negSucc 1776537, Int.ofNat 2022210, Int.negSucc 1854211, Int.ofNat 517175, Int.ofNat 449150, Int.negSucc 1128956,
    Int.ofNat 1614073, Int.negSucc 719421, Int.negSucc 313345, Int.ofNat 656201, Int.negSucc 1047821, Int.ofNat 610847, Int.ofNat 764778, Int.negSucc 1018405,
    Int.negSucc 72740, Int.ofNat 627853, Int.negSucc 180087, Int.negSucc 215720, Int.ofNat 131375, Int.ofNat 37280, Int.negSucc 49664, Int.ofNat 2111,
    Int.ofNat 11912, Int.negSucc 3259, Int.negSucc 1817, Int.ofNat 1118, Int.ofNat 95, Int.negSucc 329, Int.ofNat 145, Int.ofNat 74
],
  [
    Int.ofNat 77501, Int.negSucc 159507, Int.ofNat 180343, Int.negSucc 212812, Int.ofNat 253347, Int.negSucc 312869, Int.ofNat 363132, Int.negSucc 442664,
    Int.ofNat 486525, Int.negSucc 568907, Int.ofNat 584120, Int.negSucc 639514, Int.ofNat 602900, Int.negSucc 593191, Int.ofNat 493133, Int.negSucc 389901,
    Int.ofNat 242562, Int.negSucc 58849, Int.negSucc 84926, Int.ofNat 268943, Int.negSucc 342639, Int.ofNat 404148, Int.negSucc 369881, Int.ofNat 247556,
    Int.negSucc 132421, Int.negSucc 62702, Int.ofNat 175209, Int.negSucc 228379, Int.ofNat 244613, Int.negSucc 117568, Int.ofNat 7967, Int.ofNat 79429,
    Int.negSucc 176796, Int.ofNat 128634, Int.negSucc 27099, Int.negSucc 22180, Int.ofNat 110663, Int.negSucc 136955, Int.negSucc 11037, Int.ofNat 128065,
    Int.negSucc 59308, Int.negSucc 47807, Int.ofNat 50150, Int.ofNat 1464, Int.negSucc 20675, Int.ofNat 7041, Int.ofNat 4467, Int.negSucc 3769,
    Int.negSucc 34, Int.ofNat 1059, Int.negSucc 336, Int.negSucc 153, Int.ofNat 125, Int.negSucc 9, Int.negSucc 17, Int.ofNat 8
],
  [
    Int.ofNat 349008, Int.negSucc 699906, Int.ofNat 759985, Int.negSucc 831843, Int.ofNat 936171, Int.negSucc 1075320, Int.ofNat 1193079, Int.negSucc 1379886,
    Int.ofNat 1463266, Int.negSucc 1651393, Int.ofNat 1638096, Int.negSucc 1748604, Int.ofNat 1579806, Int.negSucc 1513809, Int.ofNat 1172333, Int.negSucc 860166,
    Int.ofNat 415727, Int.ofNat 96299, Int.negSucc 475972, Int.ofNat 955706, Int.negSucc 1077346, Int.ofNat 1179399, Int.negSucc 971654, Int.ofNat 543234,
    Int.negSucc 160223, Int.negSucc 427358, Int.ofNat 684263, Int.negSucc 753589, Int.ofNat 662579, Int.negSucc 149562, Int.negSucc 208171, Int.ofNat 449075,
    Int.negSucc 597220, Int.ofNat 233726, Int.ofNat 155070, Int.negSucc 271488, Int.ofNat 386464, Int.negSucc 184596, Int.negSucc 321042, Int.ofNat 365202,
    Int.ofNat 62730, Int.negSucc 241791, Int.ofNat 50302, Int.ofNat 90681, Int.negSucc 45052, Int.negSucc 19300, Int.ofNat 18718, Int.ofNat 972,
    Int.negSucc 4990, Int.ofNat 854, Int.ofNat 922, Int.negSucc 394, Int.negSucc 99, Int.ofNat 141, Int.negSucc 52, Int.negSucc 34
],
  [
    Int.negSucc 130711, Int.ofNat 262624, Int.negSucc 285073, Int.ofNat 312655, Int.negSucc 352356, Int.ofNat 405001, Int.negSucc 450586, Int.ofNat 520558,
    Int.negSucc 554119, Int.ofNat 623653, Int.negSucc 621484, Int.ofNat 660751, Int.negSucc 599897, Int.ofNat 572042, Int.negSucc 444693, Int.ofNat 324527,
    Int.negSucc 155719, Int.negSucc 37942, Int.ofNat 184702, Int.negSucc 363778, Int.ofNat 412638, Int.negSucc 448182, Int.ofNat 368157, Int.negSucc 204957,
    Int.ofNat 54515, Int.ofNat 166506, Int.negSucc 265781, Int.ofNat 290498, Int.negSucc 249355, Int.ofNat 54060, Int.ofNat 86110, Int.negSucc 178443,
    Int.ofNat 226692, Int.negSucc 85770, Int.negSucc 64354, Int.ofNat 111177, Int.negSucc 145776, Int.ofNat 60597, Int.ofNat 125396, Int.negSucc 134177,
    Int.negSucc 27064, Int.ofNat 91055, Int.negSucc 17777, Int.negSucc 34695, Int.ofNat 16911, Int.ofNat 7505, Int.negSucc 7182, Int.negSucc 395,
    Int.ofNat 1946, Int.negSucc 337, Int.negSucc 363, Int.ofNat 156, Int.ofNat 39, Int.negSucc 53, Int.ofNat 18, Int.ofNat 12
],
  [
    Int.negSucc 85563, Int.ofNat 171223, Int.negSucc 185052, Int.ofNat 200948, Int.negSucc 224514, Int.ofNat 255559, Int.negSucc 281605, Int.ofNat 323242,
    Int.negSucc 340631, Int.ofNat 382238, Int.negSucc 376693, Int.ofNat 400337, Int.negSucc 358776, Int.ofNat 342191, Int.negSucc 261618, Int.ofNat 189434,
    Int.negSucc 87089, Int.negSucc 29551, Int.ofNat 114484, Int.negSucc 222406, Int.ofNat 246600, Int.negSucc 267668, Int.ofNat 217665, Int.negSucc 118637,
    Int.ofNat 32257, Int.ofNat 100718, Int.negSucc 155990, Int.ofNat 169320, Int.negSucc 147692, Int.ofNat 30349, Int.ofNat 48547, Int.negSucc 100741,
    Int.ofNat 133670, Int.negSucc 50524, Int.negSucc 35943, Int.ofNat 59502, Int.negSucc 85989, Int.ofNat 42050, Int.ofNat 72132, Int.negSucc 82245,
    Int.negSucc 14473, Int.ofNat 54450, Int.negSucc 10965, Int.negSucc 20482, Int.ofNat 9939, Int.ofNat 4412, Int.negSucc 4134, Int.negSucc 259,
    Int.ofNat 1102, Int.negSucc 175, Int.negSucc 205, Int.ofNat 84, Int.ofNat 22, Int.negSucc 31, Int.ofNat 12, Int.ofNat 8
],
  [
    Int.ofNat 64679, Int.negSucc 129454, Int.ofNat 139448, Int.negSucc 150833, Int.ofNat 168010, Int.negSucc 190032, Int.ofNat 209219, Int.negSucc 238376,
    Int.ofNat 251498, Int.negSucc 279935, Int.ofNat 276457, Int.negSucc 291181, Int.ofNat 261182, Int.negSucc 246381, Int.ofNat 187101, Int.negSucc 132389,
    Int.ofNat 56081, Int.ofNat 29424, Int.negSucc 93383, Int.ofNat 170319, Int.negSucc 187962, Int.ofNat 199775, Int.negSucc 159079, Int.ofNat 83091,
    Int.negSucc 13810, Int.negSucc 84823, Int.ofNat 125688, Int.negSucc 132527, Int.ofNat 107932, Int.negSucc 15529, Int.negSucc 48071, Int.ofNat 87904,
    Int.negSucc 103103, Int.ofNat 31836, Int.ofNat 37996, Int.negSucc 57229, Int.ofNat 66341, Int.negSucc 18039, Int.negSucc 66199, Int.ofNat 58512,
    Int.ofNat 20872, Int.negSucc 43839, Int.ofNat 4195, Int.ofNat 18467, Int.negSucc 6862, Int.negSucc 4769, Int.ofNat 3366, Int.ofNat 611,
    Int.negSucc 1034, Int.ofNat 67, Int.ofNat 228, Int.negSucc 66, Int.negSucc 33, Int.ofNat 29, Int.negSucc 7, Int.negSucc 7
],
  [
    Int.ofNat 7978, Int.negSucc 15935, Int.ofNat 17211, Int.negSucc 18653, Int.ofNat 20754, Int.negSucc 23628, Int.ofNat 25838, Int.negSucc 29750,
    Int.ofNat 31022, Int.negSucc 35021, Int.ofNat 34086, Int.negSucc 36546, Int.ofNat 32361, Int.negSucc 31238, Int.ofNat 23800, Int.negSucc 17636,
    Int.ofNat 8752, Int.ofNat 1557, Int.negSucc 8450, Int.ofNat 18256, Int.negSucc 19986, Int.ofNat 22397, Int.negSucc 18725, Int.ofNat 10771,
    Int.negSucc 4888, Int.negSucc 6161, Int.ofNat 10465, Int.negSucc 12037, Int.ofNat 12393, Int.negSucc 4064, Int.negSucc 806, Int.ofNat 4434,
    Int.negSucc 9597, Int.ofNat 5502, Int.negSucc 275, Int.negSucc 777, Int.ofNat 5975, Int.negSucc 7360, Int.negSucc 1834, Int.ofNat 7327,
    Int.negSucc 1998, Int.negSucc 3256, Int.ofNat 2110, Int.ofNat 590, Int.negSucc 950, Int.ofNat 130, Int.ofNat 230, Int.negSucc 115,
    Int.negSucc 16, Int.ofNat 34, Int.negSucc 9, Int.negSucc 5, Int.ofNat 3, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0
]
]

private def cd_HH_l2a_c5_snd_p6 : List (List Int) := [
  [
    Int.negSucc 19482, Int.ofNat 38911, Int.negSucc 41718, Int.ofNat 44753, Int.negSucc 49482, Int.ofNat 55406, Int.negSucc 60576, Int.ofNat 68391,
    Int.negSucc 71706, Int.ofNat 79210, Int.negSucc 77715, Int.ofNat 81312, Int.negSucc 72290, Int.ofNat 67662, Int.negSucc 50503, Int.ofNat 34910,
    Int.negSucc 13297, Int.negSucc 10542, Int.ofNat 28155, Int.negSucc 49175, Int.ofNat 53295, Int.negSucc 55853, Int.ofNat 43563, Int.negSucc 21737,
    Int.ofNat 2089, Int.ofNat 25431, Int.negSucc 36159, Int.ofNat 37299, Int.negSucc 29480, Int.ofNat 2902, Int.ofNat 14835, Int.negSucc 25569,
    Int.ofNat 28879, Int.negSucc 7830, Int.negSucc 11895, Int.ofNat 16817, Int.negSucc 18521, Int.ofNat 3849, Int.ofNat 19722, Int.negSucc 16075,
    Int.negSucc 6965, Int.ofNat 12594, Int.negSucc 658, Int.negSucc 5518, Int.ofNat 1805, Int.ofNat 1511, Int.negSucc 950, Int.negSucc 227,
    Int.ofNat 306, Int.negSucc 7, Int.negSucc 71, Int.ofNat 17, Int.ofNat 11, Int.negSucc 8, Int.ofNat 2, Int.ofNat 2
],
  [
    Int.ofNat 2907, Int.negSucc 5805, Int.ofNat 6203, Int.negSucc 6615, Int.ofNat 7299, Int.negSucc 8094, Int.ofNat 8867, Int.negSucc 9891,
    Int.ofNat 10435, Int.negSucc 11367, Int.ofNat 11245, Int.negSucc 11573, Int.ofNat 10346, Int.negSucc 9471, Int.ofNat 6968, Int.negSucc 4538,
    Int.ofNat 1229, Int.ofNat 2302, Int.negSucc 5121, Int.ofNat 8083, Int.negSucc 8742, Int.ofNat 8815, Int.negSucc 6564, Int.ofNat 2917,
    Int.ofNat 740, Int.negSucc 5127, Int.ofNat 6862, Int.negSucc 6775, Int.ofNat 4577, Int.ofNat 324, Int.negSucc 3810, Int.ofNat 5762,
    Int.negSucc 5232, Int.ofNat 602, Int.ofNat 3356, Int.negSucc 4445, Int.ofNat 3440, Int.ofNat 1063, Int.negSucc 4987, Int.ofNat 2355,
    Int.ofNat 2549, Int.negSucc 2578, Int.negSucc 444, Int.ofNat 1381, Int.negSucc 223, Int.negSucc 467, Int.ofNat 199, Int.ofNat 99,
    Int.negSucc 81, Int.negSucc 8, Int.ofNat 23, Int.negSucc 3, Int.negSucc 4, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 3807, Int.negSucc 7590, Int.ofNat 8101, Int.negSucc 8623, Int.ofNat 9464, Int.negSucc 10494, Int.ofNat 11390, Int.negSucc 12742,
    Int.ofNat 13268, Int.negSucc 14543, Int.ofNat 14161, Int.negSucc 14715, Int.ofNat 12950, Int.negSucc 12020, Int.ofNat 8800, Int.negSucc 5927,
    Int.ofNat 1974, Int.ofNat 2316, Int.negSucc 5428, Int.ofNat 9129, Int.negSucc 9706, Int.ofNat 10033, Int.negSucc 7663, Int.ofNat 3641,
    Int.negSucc 97, Int.negSucc 4820, Int.ofNat 6602, Int.negSucc 6667, Int.ofNat 5147, Int.negSucc 295, Int.negSucc 2820, Int.ofNat 4637,
    Int.negSucc 5121, Int.ofNat 1240, Int.ofNat 2259, Int.negSucc 3021, Int.ofNat 3258, Int.negSucc 591, Int.negSucc 3600, Int.ofNat 2830,
    Int.ofNat 1338, Int.negSucc 2263, Int.ofNat 66, Int.ofNat 1009, Int.negSucc 306, Int.negSucc 283, Int.ofNat 167, Int.ofNat 45,
    Int.negSucc 55, Int.negSucc 0, Int.ofNat 13, Int.negSucc 2, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1536, Int.ofNat 3063, Int.negSucc 3270, Int.ofNat 3480, Int.negSucc 3826, Int.ofNat 4238, Int.negSucc 4616, Int.ofNat 5152,
    Int.negSucc 5393, Int.ofNat 5890, Int.negSucc 5773, Int.ofNat 5969, Int.negSucc 5284, Int.ofNat 4870, Int.negSucc 3563, Int.ofNat 2353,
    Int.negSucc 695, Int.negSucc 1086, Int.ofNat 2439, Int.negSucc 3955, Int.ofNat 4230, Int.negSucc 4313, Int.ofNat 3243, Int.negSucc 1479,
    Int.negSucc 182, Int.ofNat 2319, Int.negSucc 3121, Int.ofNat 3106, Int.negSucc 2226, Int.negSucc 37, Int.ofNat 1568, Int.negSucc 2440,
    Int.ofNat 2399, Int.negSucc 398, Int.negSucc 1340, Int.ofNat 1770, Int.negSucc 1558, Int.negSucc 161, Int.ofNat 2042, Int.negSucc 1188,
    Int.negSucc 948, Int.ofNat 1136, Int.ofNat 108, Int.negSucc 569, Int.ofNat 118, Int.ofNat 181, Int.negSucc 85, Int.negSucc 36,
    Int.ofNat 32, Int.ofNat 2, Int.negSucc 8, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 407, Int.ofNat 809, Int.negSucc 857, Int.ofNat 899, Int.negSucc 972, Int.ofNat 1058, Int.negSucc 1130, Int.ofNat 1241,
    Int.negSucc 1272, Int.ofNat 1372, Int.negSucc 1311, Int.ofNat 1342, Int.negSucc 1151, Int.ofNat 1049, Int.negSucc 732, Int.ofNat 462,
    Int.negSucc 97, Int.negSucc 285, Int.ofNat 546, Int.negSucc 859, Int.ofNat 874, Int.negSucc 878, Int.ofNat 640, Int.negSucc 269,
    Int.negSucc 33, Int.ofNat 455, Int.negSucc 577, Int.ofNat 556, Int.negSucc 416, Int.negSucc 8, Int.ofNat 250, Int.negSucc 377,
    Int.ofNat 415, Int.negSucc 83, Int.negSucc 192, Int.ofNat 224, Int.negSucc 255, Int.ofNat 64, Int.ofNat 283, Int.negSucc 236,
    Int.negSucc 102, Int.ofNat 182, Int.negSucc 6, Int.negSucc 79, Int.ofNat 24, Int.ofNat 22, Int.negSucc 12, Int.negSucc 3,
    Int.ofNat 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 360, Int.negSucc 718, Int.ofNat 764, Int.negSucc 809, Int.ofNat 886, Int.negSucc 975, Int.ofNat 1056, Int.negSucc 1173,
    Int.ofNat 1221, Int.negSucc 1327, Int.ofNat 1293, Int.negSucc 1332, Int.ofNat 1170, Int.negSucc 1073, Int.ofNat 774, Int.negSucc 502,
    Int.ofNat 130, Int.ofNat 264, Int.negSucc 559, Int.ofNat 891, Int.negSucc 941, Int.ofNat 952, Int.negSucc 707, Int.ofNat 311,
    Int.ofNat 53, Int.negSucc 523, Int.ofNat 690, Int.negSucc 679, Int.ofNat 482, Int.ofNat 19, Int.negSucc 348, Int.ofNat 532,
    Int.negSucc 522, Int.ofNat 80, Int.ofNat 296, Int.negSucc 381, Int.ofNat 337, Int.ofNat 33, Int.negSucc 445, Int.ofNat 260,
    Int.ofNat 207, Int.negSucc 248, Int.negSucc 24, Int.ofNat 124, Int.negSucc 25, Int.negSucc 39, Int.ofNat 18, Int.ofNat 7,
    Int.negSucc 7, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 11, Int.negSucc 21, Int.ofNat 20, Int.negSucc 18, Int.ofNat 16, Int.negSucc 12, Int.ofNat 8, Int.negSucc 2,
    Int.negSucc 3, Int.ofNat 9, Int.negSucc 16, Int.ofNat 23, Int.negSucc 28, Int.ofNat 32, Int.negSucc 33, Int.ofNat 31,
    Int.negSucc 25, Int.ofNat 16, Int.negSucc 4, Int.negSucc 8, Int.ofNat 20, Int.negSucc 28, Int.ofNat 29, Int.negSucc 23,
    Int.ofNat 10, Int.ofNat 6, Int.negSucc 21, Int.ofNat 28, Int.negSucc 24, Int.ofNat 9, Int.ofNat 9, Int.negSucc 24,
    Int.ofNat 25, Int.negSucc 9, Int.negSucc 10, Int.ofNat 23, Int.negSucc 18, Int.negSucc 5, Int.ofNat 23, Int.negSucc 11,
    Int.negSucc 10, Int.ofNat 12, Int.ofNat 1, Int.negSucc 6, Int.ofNat 1, Int.ofNat 2, Int.negSucc 1, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 49, Int.ofNat 98, Int.negSucc 103, Int.ofNat 108, Int.negSucc 118, Int.ofNat 128, Int.negSucc 137, Int.ofNat 150,
    Int.negSucc 155, Int.ofNat 167, Int.negSucc 161, Int.ofNat 164, Int.negSucc 142, Int.ofNat 128, Int.negSucc 89, Int.ofNat 54,
    Int.negSucc 8, Int.negSucc 40, Int.ofNat 75, Int.negSucc 114, Int.ofNat 118, Int.negSucc 117, Int.ofNat 83, Int.negSucc 33,
    Int.negSucc 12, Int.ofNat 69, Int.negSucc 87, Int.ofNat 83, Int.negSucc 56, Int.negSucc 6, Int.ofNat 47, Int.negSucc 68,
    Int.ofNat 63, Int.negSucc 6, Int.negSucc 40, Int.ofNat 48, Int.negSucc 40, Int.negSucc 7, Int.ofNat 57, Int.negSucc 30,
    Int.negSucc 28, Int.ofNat 31, Int.ofNat 4, Int.negSucc 16, Int.ofNat 2, Int.ofNat 5, Int.negSucc 2, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
]
]

def cd_HH_l2a_c5_snd_M : List (List Int) := cd_HH_l2a_c5_snd_p0 ++ cd_HH_l2a_c5_snd_p1 ++ cd_HH_l2a_c5_snd_p2 ++ cd_HH_l2a_c5_snd_p3 ++ cd_HH_l2a_c5_snd_p4 ++ cd_HH_l2a_c5_snd_p5 ++ cd_HH_l2a_c5_snd_p6
def cd_HH_l2a_c5_snd : List (List Int) × Nat := (cd_HH_l2a_c5_snd_M, 257856710455)

def cd_HH_l2a_c5 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_HH_l2a_c5_fst, cd_HH_l2a_c5_snd)
theorem cert_cd_HH_l2a_c5 :
    bTube2DPairEq (fBuildCdChunk false true 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      cd_HH_l2a_c5 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
