import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_D1_1

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LL_btenc2_p0 : List (List Int) := [
  [
    Int.negSucc 3201973868256712, Int.ofNat 341115949811739, Int.ofNat 5391851790637123, Int.ofNat 527000761290127, Int.negSucc 5225651817986816, Int.negSucc 1125845487145377, Int.ofNat 4880031055236236, Int.ofNat 1604159943061747,
    Int.negSucc 4572417941080691, Int.negSucc 2131766963597849, Int.ofNat 4017579344595337, Int.ofNat 2747282766210853, Int.negSucc 4107416390501016, Int.negSucc 2158870766512587, Int.ofNat 1727023616667699, Int.ofNat 6187244559084846,
    Int.negSucc 5983829893443413, Int.negSucc 3415050163458028, Int.ofNat 7082828028263256, Int.negSucc 1159290321587469, Int.negSucc 3204299785237271, Int.ofNat 865283483531986, Int.ofNat 1436209145191692, Int.negSucc 153435754508364,
    Int.negSucc 826110686617939, Int.negSucc 49216406311606, Int.ofNat 483017138277189, Int.ofNat 44624395432703, Int.negSucc 259740765071111, Int.negSucc 13052606766321, Int.ofNat 135306330733990, Int.negSucc 11581173049844,
    Int.negSucc 69799243827896, Int.ofNat 30030446603292, Int.ofNat 22449336895123, Int.negSucc 27970035674015, Int.ofNat 9102636304878, Int.ofNat 4220270981280, Int.negSucc 6451868834200, Int.ofNat 3968755864511,
    Int.negSucc 1608883738760, Int.ofNat 463795277283, Int.negSucc 90077952130, Int.ofNat 6994246464, Int.ofNat 2726607109, Int.negSucc 1482518482, Int.ofNat 435182891, Int.negSucc 96078954,
    Int.ofNat 17399270, Int.negSucc 2695994, Int.ofNat 369613, Int.negSucc 46737, Int.ofNat 5773, Int.negSucc 736, Int.ofNat 98, Int.negSucc 12,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7206756594285747, Int.negSucc 677498599636714, Int.negSucc 12127018818297458, Int.negSucc 1471434234225225, Int.ofNat 11650741340986442, Int.ofNat 2942575462474906, Int.negSucc 10756342947999431, Int.negSucc 4111823379594104,
    Int.ofNat 9891912116841376, Int.ofNat 5318902313453957, Int.negSucc 8470430456363912, Int.negSucc 6625848614653772, Int.ofNat 8424213944620932, Int.ofNat 5446081460837010, Int.negSucc 3405242355927760, Int.negSucc 13159503182049407,
    Int.ofNat 10528489161987819, Int.ofNat 9790088406180268, Int.negSucc 15235986554803459, Int.ofNat 1167838787011505, Int.ofNat 7159310383742976, Int.negSucc 1220718131515591, Int.negSucc 3198658605663834, Int.negSucc 32083624336755,
    Int.ofNat 1810334523170362, Int.ofNat 305338311533282, Int.negSucc 1049497409225791, Int.negSucc 194831032890707, Int.ofNat 562299895447618, Int.ofNat 74494549693930, Int.negSucc 293546939040403, Int.ofNat 2413405592276,
    Int.ofNat 154299559042307, Int.negSucc 53784533008594, Int.negSucc 54344921735927, Int.ofNat 57587777144944, Int.negSucc 15106021879021, Int.negSucc 11067678702805, Int.ofNat 13631041820810, Int.negSucc 7636290111149,
    Int.ofNat 2780634454063, Int.negSucc 661233269544, Int.ofNat 66526259756, Int.ofNat 23996854427, Int.negSucc 15891957672, Int.ofNat 5386988633, Int.negSucc 1353158169, Int.ofNat 275925629,
    Int.negSucc 47587870, Int.ofNat 7128736, Int.negSucc 951782, Int.ofNat 117378, Int.negSucc 14087, Int.ofNat 1736, Int.negSucc 222, Int.ofNat 28,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8463378890508504, Int.ofNat 619354342322603, Int.ofNat 14225100545973060, Int.ofNat 2285973037081494, Int.negSucc 13465266377105979, Int.negSucc 4254149553432981, Int.ofNat 12187176345021196, Int.ofNat 5808550356058060,
    Int.negSucc 10834887969476933, Int.negSucc 7263516516370529, Int.ofNat 8827894809086532, Int.ofNat 8644330036848756, Int.negSucc 8288470815429608, Int.negSucc 7540009290397792, Int.ofNat 3053915247253036, Int.ofNat 13957739078216310,
    Int.negSucc 6629361551098460, Int.negSucc 15589996757249516, Int.ofNat 16508068148034759, Int.ofNat 1430038345488330, Int.negSucc 8289354989132921, Int.ofNat 17280244989429, Int.ofNat 3677652674565770, Int.ofNat 776669014393493,
    Int.negSucc 2023277218862076, Int.negSucc 740802665449382, Int.ofNat 1155858172127563, Int.ofNat 414485065701594, Int.negSucc 615525069494106, Int.negSucc 176245382505713, Int.ofNat 322767373731437, Int.ofNat 43696541931974,
    Int.negSucc 175554286148668, Int.ofNat 35986513822166, Int.ofNat 71269909668716, Int.negSucc 57045095742850, Int.ofNat 7165025046738, Int.ofNat 16066095760502, Int.negSucc 14249094219297, Int.ofNat 6418431415580,
    Int.negSucc 1614531737243, Int.ofNat 25503198770, Int.ofNat 189083773261, Int.negSucc 106104006853, Int.ofNat 37785034804, Int.negSucc 10344091403, Int.ofNat 2321222254, Int.negSucc 440937252,
    Int.ofNat 72389758, Int.negSucc 10449038, Int.ofNat 1352471, Int.negSucc 161697, Int.ofNat 18679, Int.negSucc 2190, Int.ofNat 265, Int.negSucc 31,
    Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8035475361212227, Int.negSucc 446492736959412, Int.negSucc 13493231083457992, Int.negSucc 2620440588918915, Int.ofNat 12608471004329451, Int.ofNat 4681446392855268, Int.negSucc 11211580461652815, Int.negSucc 6303436425921623,
    Int.ofNat 9654211665700998, Int.ofNat 7712735821585405, Int.negSucc 7476552141355933, Int.negSucc 8897734738673342, Int.ofNat 6574866474122878, Int.ofNat 8071827767125361, Int.negSucc 2129834437699889, Int.negSucc 12051151552749444,
    Int.ofNat 1704629980799812, Int.ofNat 18046443327927194, Int.negSucc 14543465803226733, Int.negSucc 3572102508184713, Int.ofNat 7734640862188589, Int.ofNat 1113129128556649, Int.negSucc 3395530912345412, Int.negSucc 1336031936343686,
    Int.ofNat 1820378139117446, Int.ofNat 1016247232451536, Int.negSucc 1027832708026329, Int.negSucc 546149388679208, Int.ofNat 545179909208270, Int.ofNat 240313674342438, Int.negSucc 287530216834141, Int.negSucc 79731994587169,
    Int.ofNat 161675386492474, Int.negSucc 11790611063006, Int.negSucc 73633852070347, Int.ofNat 45388784107314, Int.ofNat 1857187714617, Int.negSucc 17729623694655, Int.ofNat 12065219641464, Int.negSucc 4001041450314,
    Int.ofNat 182855860892, Int.ofNat 588496395279, Int.negSucc 397153507420, Int.ofNat 164120226675, Int.negSucc 51411472811, Int.ofNat 13082698007, Int.negSucc 2797746718, Int.ofNat 513411789,
    Int.negSucc 82102430, Int.ofNat 11603139, Int.negSucc 1474108, Int.ofNat 172813, Int.negSucc 19458, Int.ofNat 2200, Int.negSucc 254, Int.ofNat 29,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5196052552278216, Int.ofNat 192427643670203, Int.ofNat 8717526075251291, Int.ofNat 2003751023494243, Int.negSucc 8030668625249831, Int.negSucc 3466119877781442, Int.ofNat 7001726294429616, Int.ofNat 4615346818505362,
    Int.negSucc 5804423181583751, Int.negSucc 5542369595881351, Int.ofNat 4209493640147555, Int.ofNat 6219284276711309, Int.negSucc 3361483745614774, Int.negSucc 5831697191600385, Int.ofNat 836724132016035, Int.ofNat 6977161650076314,
    Int.ofNat 1995479791177523, Int.negSucc 13810935740882787, Int.ofNat 8605850976932525, Int.ofNat 3762434345694572, Int.negSucc 4845374279495801, Int.negSucc 1477613377824948, Int.ofNat 2079294076958779, Int.ofNat 1280203443232824,
    Int.negSucc 1081001755674494, Int.negSucc 879681426331447, Int.ofNat 605113346242484, Int.ofNat 462584675671057, Int.negSucc 320985149379019, Int.negSucc 207726416077857, Int.ofNat 171140042731552, Int.ofNat 78947736793933,
    Int.negSucc 100451346790016, Int.negSucc 8449945002835, Int.ofNat 51663115408426, Int.negSucc 22968494338769, Int.negSucc 7351223831445, Int.ofNat 13169132969965, Int.negSucc 6729044427458, Int.ofNat 1093739062779,
    Int.ofNat 837435767116, Int.negSucc 812157625387, Int.ofNat 409573212062, Int.negSucc 150489680104, Int.ofNat 44094680547, Int.negSucc 10733144665, Int.ofNat 2222409139, Int.negSucc 397850839,
    Int.ofNat 62373419, Int.negSucc 8669769, Int.ofNat 1084853, Int.negSucc 125085, Int.ofNat 13766, Int.negSucc 1503, Int.ofNat 165, Int.negSucc 17,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1391918296981249, Int.ofNat 18003985815133, Int.negSucc 2330837801669082, Int.negSucc 764258307593468, Int.ofNat 2059210363474170, Int.ofNat 1248088680559863, Int.negSucc 1691611806611130, Int.negSucc 1629664154123792,
    Int.ofNat 1227944099036510, Int.ofNat 1885148709458154, Int.negSucc 663520155211204, Int.negSucc 1997103554387194, Int.ofNat 245053603128732, Int.ofNat 1992562559516347, Int.ofNat 188849551197185, Int.negSucc 1282304930726613,
    Int.negSucc 2739218857665941, Int.ofNat 5157864197426235, Int.negSucc 1686663091452157, Int.negSucc 1987310442663820, Int.ofNat 1099531350179671, Int.ofNat 931428734824519, Int.negSucc 405979626587457, Int.negSucc 656965705653377,
    Int.ofNat 184302493043051, Int.ofNat 409773115695168, Int.negSucc 103505828832424, Int.negSucc 210548374979968, Int.ofNat 57018297428304, Int.ofNat 97042777521390, Int.negSucc 32742000763099, Int.negSucc 42750791019863,
    Int.ofNat 23091272444857, Int.ofNat 14984519231836, Int.negSucc 16766804784662, Int.ofNat 1012737735123, Int.ofNat 6749741790620, Int.negSucc 4788488293389, Int.ofNat 929287702869, Int.ofNat 875723323022,
    Int.negSucc 962926645662, Int.ofNat 548554600826, Int.negSucc 226189301050, Int.ofNat 73983372990, Int.negSucc 20015768074, Int.ofNat 4588624259, Int.negSucc 905986801, Int.ofNat 155967482,
    Int.negSucc 23656967, Int.ofNat 3194341, Int.negSucc 388804, Int.ofNat 43422, Int.negSucc 4558, Int.ofNat 459, Int.negSucc 44, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1259336758632245, Int.negSucc 86929335951165, Int.negSucc 2113604922021295, Int.negSucc 347626534494097, Int.ofNat 2005095392248139, Int.ofNat 651013406252751, Int.negSucc 1810854840910476, Int.negSucc 885029023050949,
    Int.ofNat 1611784635778079, Int.ofNat 1111817464396851, Int.negSucc 1308243656083871, Int.negSucc 1323439720128370, Int.ofNat 1213434032241115, Int.ofNat 1181851569708292, Int.negSucc 476517259915868, Int.negSucc 2026796404243162,
    Int.ofNat 743209771969842, Int.ofNat 2638247975198225, Int.negSucc 2510110794107219, Int.negSucc 448982440079347, Int.ofNat 1420428840024047, Int.ofNat 63538872434539, Int.negSucc 692615578326343, Int.negSucc 106738559138653,
    Int.ofNat 376631936417776, Int.ofNat 91446513482824, Int.negSucc 203770964611833, Int.negSucc 50216512995636, Int.ofNat 103705449496232, Int.ofNat 20853988086193, Int.negSucc 52631481928021, Int.negSucc 3856860837601,
    Int.ofNat 27811382705915, Int.negSucc 6991142580782, Int.negSucc 10804103628374, Int.ofNat 9333061372946, Int.negSucc 1496520383244, Int.negSucc 2413642571341, Int.ofNat 2282497170622, Int.negSucc 1076464157193,
    Int.ofNat 297279874413, Int.negSucc 23790010812, Int.negSucc 22569193503, Int.ofNat 14519916979, Int.negSucc 5382154462, Int.ofNat 1501132490, Int.negSucc 340364359, Int.ofNat 65063436,
    Int.negSucc 10724335, Int.ofNat 1552117, Int.negSucc 201343, Int.ofNat 24149, Int.negSucc 2808, Int.ofNat 333, Int.negSucc 41, Int.ofNat 5,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1849484177545892, Int.ofNat 30386494090013, Int.ofNat 3096970825653814, Int.ofNat 825425704969680, Int.negSucc 2818844083153600, Int.negSucc 1400993768803657, Int.ofNat 2405955624127247, Int.ofNat 1846841512800641,
    Int.negSucc 1918052128602073, Int.negSucc 2193170382771479, Int.ofNat 1282337433261389, Int.ofNat 2410850636105299, Int.negSucc 875473334927976, Int.negSucc 2347000622786622, Int.ofNat 140569652077939, Int.ofNat 2153474206765311,
    Int.ofNat 2019066859006821, Int.negSucc 5986760740248592, Int.ofNat 2857278112359082, Int.ofNat 2083970604801950, Int.negSucc 1878606106772127, Int.negSucc 849652950278004, Int.ofNat 859381534799927, Int.ofNat 583807944770509,
    Int.negSucc 433936811860552, Int.negSucc 366473054412245, Int.ofNat 229335435077161, Int.ofNat 188612047990221, Int.negSucc 116499605018213, Int.negSucc 85581163113430, Int.ofNat 60799397271035, Int.ofNat 34412300219432,
    Int.negSucc 36142730979687, Int.negSucc 6647914023773, Int.ofNat 19941345104243, Int.negSucc 6926974729904, Int.negSucc 4221013766103, Int.ofNat 5281327103810, Int.negSucc 2206047155683, Int.ofNat 16351041716,
    Int.ofNat 558579146161, Int.negSucc 412866016798, Int.ofNat 191208643718, Int.negSucc 67130633561, Int.ofNat 19087909281, Int.negSucc 4544451956, Int.ofNat 924712322, Int.negSucc 163186237,
    Int.ofNat 25274609, Int.negSucc 3475711, Int.ofNat 430556, Int.negSucc 49109, Int.ofNat 5330, Int.negSucc 571, Int.ofNat 61, Int.negSucc 6,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_btenc2_p1 : List (List Int) := [
  [
    Int.ofNat 1050160474557730, Int.ofNat 57265989889530, Int.negSucc 1751789736511495, Int.negSucc 705452329678834, Int.ofNat 1508033077646168, Int.ofNat 1133499321978909, Int.negSucc 1177174759410734, Int.negSucc 1463637913037948,
    Int.ofNat 756274278573124, Int.ofNat 1674888318212354, Int.negSucc 252397268925659, Int.negSucc 1732459971223242, Int.negSucc 183713068489728, Int.ofNat 1813649488750445, Int.ofNat 323788893056302, Int.negSucc 589063317207999,
    Int.negSucc 3565559718524949, Int.ofNat 5115224060769059, Int.negSucc 1035503923584792, Int.negSucc 2348974208722434, Int.ofNat 1002238781753635, Int.ofNat 1072226522923662, Int.negSucc 439462675520683, Int.negSucc 642587930272090,
    Int.ofNat 193259236122993, Int.ofNat 370739378940170, Int.negSucc 93067817553425, Int.negSucc 186614950909845, Int.ofNat 45169887805046, Int.ofNat 86721642103269, Int.negSucc 24395838871657, Int.negSucc 39579605632763,
    Int.ofNat 17799320384816, Int.ofNat 15541447729833, Int.negSucc 14421956081037, Int.negSucc 701427121759, Int.ofNat 6950719546947, Int.negSucc 4293783641300, Int.ofNat 477726547952, Int.ofNat 1093784923775,
    Int.negSucc 1027991112162, Int.ofNat 556885012644, Int.negSucc 223075353726, Int.ofNat 71460172348, Int.negSucc 19011041029, Int.ofNat 4295970914, Int.negSucc 837431952, Int.ofNat 142504146,
    Int.negSucc 21384782, Int.ofNat 2858437, Int.negSucc 344422, Int.ofNat 38034, Int.negSucc 3933, Int.ofNat 388, Int.negSucc 36, Int.ofNat 3,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 68384540720224, Int.negSucc 99691766449552, Int.ofNat 105115819599362, Int.ofNat 349713170864572, Int.ofNat 19996977382831, Int.negSucc 508358119159694, Int.negSucc 165359480403664, Int.ofNat 628666896331127,
    Int.ofNat 376540365002195, Int.negSucc 662333997345209, Int.negSucc 592730661007135, Int.ofNat 582384516673804, Int.ofNat 885250010800575, Int.negSucc 740683346319076, Int.negSucc 534589922992769, Int.negSucc 778517855861183,
    Int.ofNat 3356522245472369, Int.negSucc 2567330519335086, Int.negSucc 676112088528226, Int.ofNat 1672654325724330, Int.negSucc 6032057729930, Int.negSucc 831815455589032, Int.negSucc 15694404137063, Int.ofNat 438359621420384,
    Int.ofNat 46294897162116, Int.negSucc 229750479850382, Int.negSucc 37685645719403, Int.ofNat 112415935019368, Int.ofNat 22469376252444, Int.negSucc 53746770669157, Int.negSucc 10827663234823, Int.ofNat 27885817413271,
    Int.ofNat 2129449561605, Int.negSucc 15866294555294, Int.ofNat 4923501070363, Int.ofNat 5874450223972, Int.negSucc 6226044721703, Int.ofNat 1938200049058, Int.ofNat 941072605594, Int.negSucc 1467846690312,
    Int.ofNat 969414712623, Int.negSucc 446352057406, Int.ofNat 160332347750, Int.negSucc 47152589311, Int.ofNat 11663517005, Int.negSucc 2469713945, Int.ofNat 453505567, Int.negSucc 72974882,
    Int.ofNat 10384099, Int.negSucc 1317749, Int.ofNat 150291, Int.negSucc 15470, Int.ofNat 1420, Int.negSucc 107, Int.ofNat 4, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 410958151389772, Int.ofNat 87073157218914, Int.ofNat 695831913672211, Int.negSucc 70206378432666, Int.negSucc 724723101213619, Int.ofNat 52004141289270, Int.ofNat 736415723605175, Int.negSucc 35458273039659,
    Int.negSucc 780968591247598, Int.negSucc 24198994162832, Int.ofNat 792817129263999, Int.ofNat 141854034628592, Int.negSucc 923492921194689, Int.ofNat 1426598624288, Int.ofNat 457430196112859, Int.ofNat 1162745311866623,
    Int.negSucc 2171752093545940, Int.ofNat 554097043969273, Int.ofNat 1250027942906477, Int.negSucc 819567572094907, Int.negSucc 453221052607120, Int.ofNat 450297463431813, Int.ofNat 217605361806472, Int.negSucc 199709543740591,
    Int.negSucc 140248836779327, Int.ofNat 88408760962338, Int.ofNat 85245602346649, Int.negSucc 40767220072259, Int.negSucc 46245534351094, Int.ofNat 20663948110924, Int.ofNat 23549528596831, Int.negSucc 13249536505455,
    Int.negSucc 10661195466357, Int.ofNat 10784953642544, Int.ofNat 1100859569897, Int.negSucc 6338561004562, Int.ofNat 3842312864143, Int.negSucc 209351780362, Int.negSucc 1289335382010, Int.ofNat 1159002436603,
    Int.negSucc 623889010096, Int.ofNat 248557281411, Int.negSucc 78609607294, Int.ofNat 20404581845, Int.negSucc 4428175772, Int.ofNat 812173065, Int.negSucc 126587249, Int.ofNat 16770086,
    Int.negSucc 1872071, Int.ofNat 170319, Int.negSucc 10866, Int.negSucc 80, Int.ofNat 212, Int.negSucc 57, Int.ofNat 11, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 409893348309364, Int.negSucc 51408908367210, Int.negSucc 690741030624356, Int.negSucc 42229229357043, Int.ofNat 679134912392061, Int.ofNat 108654378142623, Int.negSucc 645047449038313, Int.negSucc 161665955937221,
    Int.ofNat 621528145128858, Int.ofNat 228459067224733, Int.negSucc 565575814529461, Int.negSucc 314812478667414, Int.ofNat 598375813864633, Int.ofNat 228297785481990, Int.negSucc 266195528075820, Int.negSucc 858155735408642,
    Int.ofNat 1012941168238962, Int.ofNat 270758290164438, Int.negSucc 971245696168384, Int.ofNat 257316490688469, Int.ofNat 428570004827103, Int.negSucc 167731053472261, Int.negSucc 199548163444717, Int.ofNat 52398966174934,
    Int.ofNat 117586020225621, Int.negSucc 11961523271219, Int.negSucc 68644367382113, Int.ofNat 3484355135407, Int.ofNat 36657119006723, Int.negSucc 2780004980312, Int.negSucc 18871533484364, Int.ofNat 3836839618629,
    Int.ofNat 9408991362830, Int.negSucc 5253466863202, Int.negSucc 2571061096681, Int.ofNat 4161893032799, Int.negSucc 1694759279632, Int.negSucc 404484622486, Int.ofNat 925595890370, Int.negSucc 638869067609,
    Int.ofNat 288237945257, Int.negSucc 96163205888, Int.ofNat 24461533445, Int.negSucc 4630472551, Int.ofNat 560579955, Int.negSucc 145473, Int.negSucc 21281224, Int.ofNat 6826092,
    Int.negSucc 1457393, Int.ofNat 248510, Int.negSucc 36432, Int.ofNat 4883, Int.negSucc 642, Int.ofNat 87, Int.negSucc 12, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 233507510666665, Int.ofNat 21889370370209, Int.ofNat 392819633240294, Int.ofNat 47507421229645, Int.negSucc 377748277868830, Int.negSucc 95417443773754, Int.ofNat 348773366210379, Int.ofNat 133242610681440,
    Int.negSucc 321165258417253, Int.negSucc 172797462482982, Int.ofNat 275131514114421, Int.ofNat 215497386484347, Int.negSucc 273458198032003, Int.negSucc 177952537515397, Int.ofNat 111864078416120, Int.ofNat 425947493874158,
    Int.negSucc 336512391125009, Int.negSucc 325666771683708, Int.ofNat 495530396252152, Int.negSucc 29973483037078, Int.negSucc 238812976978478, Int.ofNat 36823779482531, Int.ofNat 109716796085379, Int.ofNat 883821990988,
    Int.negSucc 62177190482808, Int.negSucc 9171548464466, Int.ofNat 35622814674546, Int.ofNat 5815499184067, Int.negSucc 18882400315550, Int.negSucc 2156318375301, Int.ofNat 9777935058690, Int.negSucc 219450072723,
    Int.negSucc 5101534505008, Int.ofNat 1839067553350, Int.ofNat 1772541155212, Int.negSucc 1917865073175, Int.ofNat 517765365418, Int.ofNat 358643930057, Int.negSucc 451676354420, Int.ofNat 255627764738,
    Int.negSucc 94269626977, Int.ofNat 23022245100, Int.negSucc 2647962212, Int.negSucc 650950395, Int.ofNat 487203647, Int.negSucc 169298515, Int.ofNat 42975311, Int.negSucc 8813236,
    Int.ofNat 1525319, Int.negSucc 229036, Int.ofNat 30636, Int.negSucc 3785, Int.ofNat 455, Int.negSucc 56, Int.ofNat 7, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 91132065093770, Int.negSucc 6840076363939, Int.negSucc 153152761974134, Int.negSucc 23945807582759, Int.ofNat 145315236151400, Int.ofNat 44958049897588, Int.negSucc 131806580174260, Int.negSucc 61478497137555,
    Int.ofNat 117750260892955, Int.ofNat 77251982465097, Int.negSucc 96524735224897, Int.negSucc 92415238994439, Int.ofNat 91185215866111, Int.ofNat 80454369628953, Int.negSucc 34471466631223, Int.negSucc 151738321666791,
    Int.ofNat 75996806550677, Int.ofNat 166464145890151, Int.negSucc 180103561196614, Int.negSucc 14995178998435, Int.ofNat 91876422540486, Int.negSucc 937391777659, Int.negSucc 41790528585329, Int.negSucc 7398522568029,
    Int.ofNat 23080291918207, Int.ofNat 7262403069838, Int.negSucc 13061294483687, Int.negSucc 4071332238429, Int.ofNat 6891566083828, Int.ofNat 1706595460071, Int.negSucc 3584916554779, Int.negSucc 369721649819,
    Int.ofNat 1928542814366, Int.negSucc 449951882878, Int.negSucc 762129898744, Int.ofNat 642860568254, Int.negSucc 98351592583, Int.negSucc 169444237514, Int.ofNat 158606232364, Int.negSucc 74621940110,
    Int.ofNat 20588456482, Int.negSucc 1634276213, Int.negSucc 1577111520, Int.ofNat 1014293882, Int.negSucc 376507872, Int.ofNat 105197461, Int.negSucc 23896520, Int.ofNat 4576509,
    Int.negSucc 755734, Int.ofNat 109573, Int.negSucc 14236, Int.ofNat 1709, Int.negSucc 198, Int.ofNat 23, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 25219242634006, Int.ofNat 1579993573354, Int.ofNat 42356058905575, Int.ofNat 7627053744409, Int.negSucc 39819239416194, Int.negSucc 13864033488330, Int.ofNat 35674747675072, Int.ofNat 18761221695481,
    Int.negSucc 31171717187156, Int.negSucc 23179835037187, Int.ofNat 24695640492049, Int.ofNat 27091776539695, Int.negSucc 22356997308158, Int.negSucc 24264796138019, Int.ofNat 7812983656716, Int.ofNat 39327395711433,
    Int.negSucc 10917608586305, Int.negSucc 53152188904094, Int.ofNat 47341216484549, Int.ofNat 8921542770551, Int.negSucc 25037983119556, Int.negSucc 2173185193028, Int.ofNat 11254406033642, Int.ofNat 3357607147499,
    Int.negSucc 6100601249231, Int.negSucc 2706159397576, Int.ofNat 3428824106770, Int.ofNat 1469856344961, Int.negSucc 1806686305127, Int.negSucc 637244441558, Int.ofNat 944526586672, Int.ofNat 189179254211,
    Int.negSucc 520334167844, Int.ofNat 73239371318, Int.ofNat 223721270823, Int.negSucc 157437479506, Int.ofNat 7531087753, Int.ofNat 52339503553, Int.negSucc 40445239868, Int.ofNat 15856045585,
    Int.negSucc 2628367581, Int.negSucc 934640054, Int.ofNat 927579504, Int.negSucc 423401187, Int.ofNat 139113486, Int.negSucc 36431924, Int.ofNat 7944281, Int.negSucc 1478706,
    Int.ofNat 239060, Int.negSucc 34084, Int.ofNat 4364, Int.negSucc 516, Int.ofNat 58, Int.negSucc 6, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4755076578085, Int.negSucc 221410921255, Int.negSucc 7979280402342, Int.negSucc 1681049240971, Int.ofNat 7413501921277, Int.ofNat 2962522836613, Int.negSucc 6531406848107, Int.negSucc 3963659552342,
    Int.ofNat 5536920811118, Int.ofNat 4816223386244, Int.negSucc 4164629916411, Int.negSucc 5484292025016, Int.ofNat 3513295960873, Int.ofNat 5071986363619, Int.negSucc 1047681188691, Int.negSucc 6788112961176,
    Int.negSucc 399427226302, Int.ofNat 11716045302000, Int.negSucc 8217637258333, Int.negSucc 2930508097414, Int.ofNat 4597853435094, Int.ofNat 1106563360165, Int.negSucc 2083728319565, Int.negSucc 1012029604683,
    Int.ofNat 1124206853584, Int.ofNat 703030394818, Int.negSucc 628290774586, Int.negSucc 367482022967, Int.ofNat 329129595826, Int.ofNat 161714965946, Int.negSucc 172263519835, Int.negSucc 56553920322,
    Int.ofNat 97442743505, Int.negSucc 2288908300, Int.negSucc 46085808645, Int.ofNat 25585030247, Int.ofNat 3101853054, Int.negSucc 11320610660, Int.ofNat 6976212596, Int.negSucc 1942625367,
    Int.negSucc 198439510, Int.ofNat 495484104, Int.negSucc 289247138, Int.ofNat 113327741, Int.negSucc 34475270, Int.ofNat 8605650, Int.negSucc 1814831, Int.ofNat 329479,
    Int.negSucc 52235, Int.ofNat 7328, Int.negSucc 924, Int.ofNat 107, Int.negSucc 12, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_btenc2_p2 : List (List Int) := [
  [
    Int.negSucc 469956958210, Int.negSucc 55430602258, Int.ofNat 777667225341, Int.ofNat 397848832401, Int.negSucc 649399259120, Int.negSucc 636321017906, Int.ofNat 464580331586, Int.ofNat 809799267522,
    Int.negSucc 237883777486, Int.negSucc 927790551798, Int.negSucc 42844497622, Int.ofNat 939908430336, Int.ofNat 320077996959, Int.negSucc 1043149988223, Int.negSucc 250044221181, Int.ofNat 28770861061,
    Int.ofNat 2634928728210, Int.negSucc 3170233700666, Int.ofNat 239351515175, Int.ofNat 1785846052915, Int.negSucc 620161695688, Int.negSucc 851722313960, Int.ofNat 393009518282, Int.ofNat 436914635903,
    Int.negSucc 205243846121, Int.negSucc 218694079112, Int.ofNat 95981476758, Int.ofNat 101839330009, Int.negSucc 41563299844, Int.negSucc 45800355125, Int.ofNat 19228514247, Int.ofNat 20553549861,
    Int.negSucc 11823562245, Int.negSucc 7678861935, Int.ofNat 8476907273, Int.negSucc 164279735, Int.negSucc 3738143848, Int.ofNat 2484288085, Int.negSucc 362380337, Int.negSucc 564073039,
    Int.ofNat 558623715, Int.negSucc 306908091, Int.ofNat 123508653, Int.negSucc 39576344, Int.ofNat 10505621, Int.negSucc 2365002, Int.ofNat 458787, Int.negSucc 77635,
    Int.ofNat 11578, Int.negSucc 1537, Int.ofNat 183, Int.negSucc 20, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 105024439598, Int.ofNat 35115780115, Int.negSucc 168233640098, Int.negSucc 148689998957, Int.ofNat 127342316808, Int.ofNat 236310062895, Int.negSucc 61633063109, Int.negSucc 295864970285,
    Int.negSucc 17908342907, Int.ofNat 335898189409, Int.ofNat 113710208175, Int.negSucc 334573642959, Int.negSucc 238535113433, Int.ofNat 413146157617, Int.ofNat 101410627900, Int.ofNat 212748468421,
    Int.negSucc 1446734607457, Int.ofNat 1554647565563, Int.negSucc 86577481654, Int.negSucc 925435776313, Int.ofNat 424837252413, Int.ofNat 333054472973, Int.negSucc 267457024604, Int.negSucc 104336669750,
    Int.ofNat 115925832063, Int.ofNat 37161126241, Int.negSucc 41647964210, Int.negSucc 16959040334, Int.ofNat 13684704212, Int.ofNat 8984345710, Int.negSucc 4925097201, Int.negSucc 4925159012,
    Int.ofNat 2728481168, Int.ofNat 2373307901, Int.negSucc 2254043992, Int.negSucc 288405946, Int.ofNat 1318072384, Int.negSucc 762155779, Int.ofNat 27577699, Int.ofNat 256982835,
    Int.negSucc 223188358, Int.ofNat 117800604, Int.negSucc 46411043, Int.ofNat 14650247, Int.negSucc 3840023, Int.ofNat 854351, Int.negSucc 163847, Int.ofNat 27409,
    Int.negSucc 4040, Int.ofNat 529, Int.negSucc 62, Int.ofNat 6, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 181960749965, Int.ofNat 35027750975, Int.ofNat 307682382796, Int.negSucc 20361989961, Int.negSucc 316114461389, Int.ofNat 9683289962, Int.ofNat 319452640577, Int.ofNat 3004490062,
    Int.negSucc 329771287486, Int.negSucc 23962641850, Int.ofNat 335452977281, Int.ofNat 76273958565, Int.negSucc 383382586973, Int.negSucc 19079528848, Int.ofNat 203584341832, Int.ofNat 448913759980,
    Int.negSucc 804002867020, Int.ofNat 49592376726, Int.ofNat 692631696214, Int.negSucc 376269903613, Int.negSucc 296197967139, Int.ofNat 308428537456, Int.ofNat 86197637563, Int.negSucc 166054368929,
    Int.negSucc 21507500927, Int.ofNat 72540505251, Int.ofNat 7995523668, Int.negSucc 28596824138, Int.negSucc 5174017619, Int.ofNat 11539037630, Int.ofNat 3363721934, Int.negSucc 5653843969,
    Int.negSucc 1484846608, Int.ofNat 3530642834, Int.negSucc 461824219, Int.negSucc 1665339357, Int.ofNat 1302303918, Int.negSucc 221815287, Int.negSucc 327246684, Int.ofNat 344477072,
    Int.negSucc 195440170, Int.ofNat 79733566, Int.negSucc 25430305, Int.ofNat 6581010, Int.negSucc 1408200, Int.ofNat 251285, Int.negSucc 37379, Int.ofNat 4574,
    Int.negSucc 440, Int.ofNat 27, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 44934910953, Int.negSucc 35360825328, Int.negSucc 81347621798, Int.ofNat 79484743475, Int.ofNat 102059621914, Int.negSucc 117274143897, Int.negSucc 134631068167, Int.ofNat 138489260152,
    Int.ofNat 174461400806, Int.negSucc 149791470545, Int.negSucc 221968888697, Int.ofNat 125212945965, Int.ofNat 307466677841, Int.negSucc 197948284961, Int.negSucc 139317477155, Int.negSucc 340711116602,
    Int.ofNat 1145261315663, Int.negSucc 842106727014, Int.negSucc 290067387089, Int.ofNat 694559667370, Int.negSucc 112728923998, Int.negSucc 330060445866, Int.ofNat 132444838979, Int.ofNat 126996135668,
    Int.negSucc 70356049692, Int.negSucc 45910304068, Int.ofNat 26970979277, Int.ofNat 17545961000, Int.negSucc 8239003802, Int.negSucc 7740621491, Int.ofNat 2305408653, Int.ofNat 4018322980,
    Int.negSucc 1131522509, Int.negSucc 2200070492, Int.ofNat 1317610249, Int.ofNat 637653197, Int.negSucc 1076510618, Int.ofNat 461033754, Int.ofNat 89152071, Int.negSucc 240804735,
    Int.ofNat 175777560, Int.negSucc 84921966, Int.ofNat 31344266, Int.negSucc 9355905, Int.ofNat 2328594, Int.negSucc 492815, Int.ofNat 89945, Int.negSucc 14314,
    Int.ofNat 2005, Int.negSucc 249, Int.ofNat 27, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 86173413246, Int.negSucc 6865102769, Int.negSucc 143391302724, Int.negSucc 16157888404, Int.ofNat 142072902105, Int.ofNat 36314212575, Int.negSucc 132597999159, Int.negSucc 50887539831,
    Int.ofNat 125513999242, Int.ofNat 67836122086, Int.negSucc 112462389816, Int.negSucc 90028520105, Int.ofNat 108314808572, Int.ofNat 86341658824, Int.negSucc 71973705745, Int.negSucc 126529326832,
    Int.ofNat 23899278608, Int.ofNat 311511210722, Int.negSucc 305472523293, Int.negSucc 59406898817, Int.ofNat 239208684461, Int.negSucc 56301706565, Int.negSucc 117301897640, Int.ofNat 55769919115,
    Int.ofNat 47149736472, Int.negSucc 30236364820, Int.negSucc 17894527253, Int.ofNat 12756467300, Int.ofNat 7180435106, Int.negSucc 5000454220, Int.negSucc 3185521468, Int.ofNat 2324205033,
    Int.ofNat 1373321360, Int.negSucc 1503125073, Int.negSucc 167834131, Int.ofNat 829133087, Int.negSucc 438922232, Int.negSucc 24806905, Int.ofNat 173068601, Int.negSucc 129120737,
    Int.ofNat 59025557, Int.negSucc 19318834, Int.ofNat 4649993, Int.negSucc 769338, Int.ofNat 52538, Int.ofNat 16794, Int.negSucc 8073, Int.ofNat 2088,
    Int.negSucc 408, Int.ofNat 66, Int.negSucc 9, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 46890563906, Int.ofNat 18848836440, Int.ofNat 81213663667, Int.negSucc 32817045455, Int.negSucc 90334185737, Int.ofNat 45198927815, Int.ofNat 103297282242, Int.negSucc 50670376504,
    Int.negSucc 119452994046, Int.ofNat 52092866630, Int.ofNat 138977072652, Int.negSucc 33699736378, Int.negSucc 178381170839, Int.ofNat 69700196217, Int.ofNat 88779741724, Int.ofNat 194948992713,
    Int.negSucc 548128097464, Int.ofNat 298795151692, Int.ofNat 247591310834, Int.negSucc 326045586500, Int.negSucc 24732595827, Int.ofNat 192272512305, Int.negSucc 33481384809, Int.negSucc 88138887730,
    Int.ofNat 26724737201, Int.ofNat 35315613141, Int.negSucc 12165766521, Int.negSucc 13514135766, Int.ofNat 4050347040, Int.ofNat 5483617712, Int.negSucc 1165748492, Int.negSucc 2580944879,
    Int.ofNat 591527017, Int.ofNat 1331625938, Int.negSucc 719910103, Int.negSucc 394921211, Int.ofNat 596663906, Int.negSucc 234914351, Int.negSucc 60411378, Int.ofNat 131867068,
    Int.negSucc 91866972, Int.ofNat 42926265, Int.negSucc 15379345, Int.ofNat 4460139, Int.negSucc 1078162, Int.ofNat 221340, Int.negSucc 39109, Int.ofNat 6009,
    Int.negSucc 810, Int.ofNat 96, Int.negSucc 10, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 28718069126, Int.negSucc 348483541, Int.ofNat 46911769200, Int.ofNat 11527880225, Int.negSucc 46082907421, Int.negSucc 22834838749, Int.ofNat 39985782337, Int.ofNat 29623941915,
    Int.negSucc 35765275615, Int.negSucc 38539625389, Int.ofNat 27104518848, Int.ofNat 46033638484, Int.negSucc 18445682810, Int.negSucc 52506275573, Int.ofNat 20746782647, Int.ofNat 20986764338,
    Int.ofNat 92691215435, Int.negSucc 205284165650, Int.ofNat 92365161824, Int.ofNat 104383386417, Int.negSucc 117748958251, Int.negSucc 18276851804, Int.ofNat 74884372383, Int.negSucc 8421475982,
    Int.negSucc 36308027200, Int.ofNat 8806082099, Int.ofNat 15236676941, Int.negSucc 4618495487, Int.negSucc 6072532746, Int.ofNat 2007533174, Int.ofNat 2505205100, Int.negSucc 1017329337,
    Int.negSucc 1055782814, Int.ofNat 746225656, Int.ofNat 241371921, Int.negSucc 470365064, Int.ofNat 184769240, Int.ofNat 51195910, Int.negSucc 99206093, Int.ofNat 61897512,
    Int.negSucc 24521232, Int.ofNat 6714689, Int.negSucc 1165060, Int.ofNat 36600, Int.ofNat 57487, Int.negSucc 24971, Int.ofNat 6766, Int.negSucc 1419,
    Int.ofNat 246, Int.negSucc 36, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 23785449815, Int.negSucc 7989031414, Int.negSucc 40705898856, Int.ofNat 12884030015, Int.ofNat 44916313043, Int.negSucc 16654684200, Int.negSucc 49917990915, Int.ofNat 18098507241,
    Int.ofNat 56609269550, Int.negSucc 17507734420, Int.negSucc 64445735095, Int.ofNat 8012335077, Int.ofNat 80078389852, Int.negSucc 21844235276, Int.negSucc 43967566382, Int.negSucc 83442193517,
    Int.ofNat 215643106409, Int.negSucc 84796001290, Int.negSucc 132007797955, Int.ofNat 122810516155, Int.ofNat 40292206235, Int.negSucc 86872501945, Int.negSucc 1480794565, Int.ofNat 45640071113,
    Int.negSucc 5545533050, Int.negSucc 20017963076, Int.ofNat 3419954477, Int.ofNat 7972130420, Int.negSucc 1220588417, Int.negSucc 3202103773, Int.ofNat 342219960, Int.ofNat 1452199782,
    Int.negSucc 222570713, Int.negSucc 729059022, Int.ofNat 342789900, Int.ofNat 223958593, Int.negSucc 299484284, Int.ofNat 107908065, Int.ofNat 35431083, Int.negSucc 65735040,
    Int.ofNat 44070877, Int.negSucc 20080070, Int.ofNat 7047091, Int.negSucc 2006190, Int.ofNat 476515, Int.negSucc 96139, Int.ofNat 16686, Int.negSucc 2516,
    Int.ofNat 332, Int.negSucc 38, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_btenc2_p3 : List (List Int) := [
  [
    Int.ofNat 8986633120, Int.ofNat 653188490, Int.negSucc 14423832093, Int.negSucc 4615990793, Int.ofNat 14423597658, Int.ofNat 9307132356, Int.negSucc 11866456135, Int.negSucc 11668561548,
    Int.ofNat 10659122645, Int.ofNat 15702177398, Int.negSucc 6884625352, Int.negSucc 18245645402, Int.ofNat 2678945648, Int.ofNat 22275104200, Int.negSucc 6446445700, Int.negSucc 3681957712,
    Int.negSucc 50051617883, Int.ofNat 85992070156, Int.negSucc 22171267750, Int.negSucc 58042628512, Int.ofNat 46042418749, Int.ofNat 20449831659, Int.negSucc 35766070733, Int.negSucc 2782701033,
    Int.ofNat 19813078119, Int.negSucc 1525990615, Int.negSucc 9033566538, Int.ofNat 1385077964, Int.ofNat 3738995917, Int.negSucc 752783670, Int.negSucc 1549630565, Int.ofNat 459269512,
    Int.ofNat 655203766, Int.negSucc 391737269, Int.negSucc 163849703, Int.ofNat 265848892, Int.negSucc 97335029, Int.negSucc 31583264, Int.ofNat 55845105, Int.negSucc 34766701,
    Int.ofNat 14145602, Int.negSucc 4166623, Int.ofNat 886881, Int.negSucc 117661, Int.negSucc 751, Int.ofNat 5679, Int.negSucc 1949, Int.ofNat 445,
    Int.negSucc 80, Int.ofNat 12, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9054087586, Int.ofNat 3073371681, Int.ofNat 15398453988, Int.negSucc 5358440143, Int.negSucc 17436656185, Int.ofNat 6729376493, Int.ofNat 19511949714, Int.negSucc 7396905718,
    Int.negSucc 22560081108, Int.ofNat 6887776081, Int.ofNat 25870912789, Int.negSucc 2802013101, Int.negSucc 31902454949, Int.ofNat 7561479243, Int.ofNat 19024474369, Int.ofNat 31467483595,
    Int.negSucc 79918987536, Int.ofNat 24369810545, Int.ofNat 55762417890, Int.negSucc 42076577231, Int.negSucc 23609832122, Int.ofNat 33745811635, Int.ofNat 6151802737, Int.negSucc 19587985711,
    Int.negSucc 542746268, Int.ofNat 9244078852, Int.negSucc 258905149, Int.negSucc 3857585455, Int.ofNat 82032517, Int.ofNat 1582345477, Int.ofNat 10405396, Int.negSucc 722486380,
    Int.ofNat 43046375, Int.ofNat 369205401, Int.negSucc 143398271, Int.negSucc 122501024, Int.ofNat 142605972, Int.negSucc 46101088, Int.negSucc 19987387, Int.ofNat 31887228,
    Int.negSucc 20672333, Int.ofNat 9250958, Int.negSucc 3208898, Int.ofNat 906312, Int.negSucc 214157, Int.ofNat 43081, Int.negSucc 7471, Int.ofNat 1128,
    Int.negSucc 149, Int.ofNat 17, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3477804445, Int.negSucc 128212402, Int.ofNat 5589452866, Int.ofNat 1380609456, Int.negSucc 5763435173, Int.negSucc 3083013759, Int.ofNat 4880357064, Int.ofNat 3823770284,
    Int.negSucc 4739346780, Int.negSucc 5518489291, Int.ofNat 3368516318, Int.ofNat 6563040773, Int.negSucc 2088471861, Int.negSucc 7943494687, Int.ofNat 2834007774, Int.ofNat 3273353761,
    Int.ofNat 14529705616, Int.negSucc 28302041727, Int.ofNat 6051304013, Int.ofNat 22392346511, Int.negSucc 16159604895, Int.negSucc 10040008954, Int.ofNat 14434285233, Int.ofNat 2548146423,
    Int.negSucc 8785416137, Int.ofNat 13843063, Int.ofNat 4260430814, Int.negSucc 388203853, Int.negSucc 1832085714, Int.ofNat 279684572, Int.ofNat 775570381, Int.negSucc 203986866,
    Int.negSucc 331690924, Int.ofNat 192189160, Int.ofNat 82641033, Int.negSucc 133847999, Int.ofNat 51071666, Int.ofNat 14152808, Int.negSucc 28015523, Int.ofNat 18347911,
    Int.negSucc 7956880, Int.ofNat 2584035, Int.negSucc 653714, Int.ofNat 128978, Int.negSucc 18910, Int.ofNat 1634, Int.ofNat 84, Int.negSucc 69,
    Int.ofNat 17, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3029338043, Int.negSucc 1165659221, Int.negSucc 5136620508, Int.ofNat 2327162027, Int.ofNat 6089919616, Int.negSucc 2936245957, Int.negSucc 6991442709, Int.ofNat 3329837221,
    Int.ofNat 8407031903, Int.negSucc 3088374527, Int.negSucc 9834412342, Int.ofNat 1483491313, Int.ofNat 12228833171, Int.negSucc 3137187571, Int.negSucc 7652679878, Int.negSucc 11629676808,
    Int.ofNat 30404295204, Int.negSucc 9175185872, Int.negSucc 20786261134, Int.ofNat 14587232106, Int.ofNat 10086450758, Int.negSucc 12139056295, Int.negSucc 3738688058, Int.ofNat 7472736887,
    Int.ofNat 1121117187, Int.negSucc 3723645307, Int.negSucc 344647639, Int.ofNat 1622305204, Int.ofNat 153973311, Int.negSucc 686615595, Int.negSucc 77795230, Int.ofNat 322170675,
    Int.ofNat 10157208, Int.negSucc 171441839, Int.ofNat 54091873, Int.ofNat 61879742, Int.negSucc 64099984, Int.ofNat 18573544, Int.ofNat 10395501, Int.negSucc 14808254,
    Int.ofNat 9362377, Int.negSucc 4142954, Int.ofNat 1429540, Int.negSucc 403148, Int.ofNat 95396, Int.negSucc 19267, Int.ofNat 3363, Int.negSucc 512,
    Int.ofNat 68, Int.negSucc 8, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1714126576, Int.negSucc 86558481, Int.negSucc 2801278539, Int.negSucc 320483373, Int.ofNat 2925621712, Int.ofNat 913145304, Int.negSucc 2649451627, Int.negSucc 1157201378,
    Int.ofNat 2714403072, Int.ofNat 1846767594, Int.negSucc 2259872950, Int.negSucc 2357062576, Int.ofNat 2043062909, Int.ofNat 2617809273, Int.negSucc 1566047875, Int.negSucc 2963776395,
    Int.negSucc 1362713318, Int.ofNat 7974408411, Int.negSucc 2932944946, Int.negSucc 6749860853, Int.ofNat 5652967114, Int.ofNat 3472193609, Int.negSucc 5328658791, Int.negSucc 1033893347,
    Int.ofNat 3438698996, Int.ofNat 55369582, Int.negSucc 1743500237, Int.ofNat 133047154, Int.ofNat 775353874, Int.negSucc 111886567, Int.negSucc 336356377, Int.ofNat 89382928,
    Int.ofNat 145640226, Int.negSucc 87299198, Int.negSucc 34910926, Int.ofNat 60613272, Int.negSucc 24854903, Int.negSucc 5263048, Int.ofNat 12654994, Int.negSucc 8760611,
    Int.ofNat 4003612, Int.negSucc 1384197, Int.ofNat 380677, Int.negSucc 85019, Int.ofNat 15465, Int.negSucc 2250, Int.ofNat 245, Int.negSucc 14,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1064672786, Int.ofNat 474194330, Int.ofNat 1805931782, Int.negSucc 1040758562, Int.negSucc 2237733931, Int.ofNat 1330940604, Int.ofNat 2638030702, Int.negSucc 1544987774,
    Int.negSucc 3290729494, Int.ofNat 1440984978, Int.ofNat 3911888548, Int.negSucc 804368562, Int.negSucc 4931133645, Int.ofNat 1458753588, Int.ofNat 3101644162, Int.ofNat 4698299352,
    Int.negSucc 12717263030, Int.ofNat 4537111955, Int.ofNat 7665998762, Int.negSucc 5676206267, Int.negSucc 3793221844, Int.ofNat 4444086819, Int.ofNat 1679295539, Int.negSucc 2768922737,
    Int.negSucc 682084674, Int.ofNat 1427292255, Int.ofNat 281884003, Int.negSucc 644740944, Int.negSucc 129777362, Int.ofNat 282305813, Int.ofNat 60630214, Int.negSucc 137428615,
    Int.negSucc 16202177, Int.ofNat 76939765, Int.negSucc 19476370, Int.negSucc 30073153, Int.ofNat 28396781, Int.negSucc 7397189, Int.negSucc 5197563, Int.ofNat 6809638,
    Int.negSucc 4223663, Int.ofNat 1854227, Int.negSucc 637779, Int.ofNat 179806, Int.negSucc 42624, Int.ofNat 8639, Int.negSucc 1516, Int.ofNat 232,
    Int.negSucc 31, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 920139476, Int.ofNat 93802219, Int.ofNat 1523724264, Int.ofNat 76688320, Int.negSucc 1579125241, Int.negSucc 303987059, Int.ofNat 1482341547, Int.ofNat 406921958,
    Int.negSucc 1526652907, Int.negSucc 695255378, Int.ofNat 1360023938, Int.ofNat 953090262, Int.negSucc 1374284212, Int.negSucc 930968988, Int.ofNat 837337556, Int.ofNat 1937556609,
    Int.negSucc 1148832207, Int.negSucc 2259841446, Int.ofNat 1783401494, Int.ofNat 1759519259, Int.negSucc 2144715406, Int.negSucc 991888905, Int.ofNat 1955316285, Int.ofNat 313437475,
    Int.negSucc 1295433422, Int.negSucc 8782752, Int.ofNat 677241412, Int.negSucc 53082632, Int.negSucc 309810656, Int.ofNat 45304331, Int.ofNat 137672514, Int.negSucc 37619146,
    Int.negSucc 60503182, Int.ofNat 37443606, Int.ofNat 14122129, Int.negSucc 25953726, Int.ofNat 11154984, Int.ofNat 1940514, Int.negSucc 5430031, Int.ofNat 3885646,
    Int.negSucc 1823478, Int.ofNat 647471, Int.negSucc 183363, Int.ofNat 42396, Int.negSucc 8065, Int.ofNat 1253, Int.negSucc 154, Int.ofNat 13,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 540182425, Int.negSucc 229631210, Int.negSucc 916865911, Int.ofNat 487309116, Int.ofNat 1118608805, Int.negSucc 615994778, Int.negSucc 1299328432, Int.ofNat 716184914,
    Int.ofNat 1609502243, Int.negSucc 650700699, Int.negSucc 1883014015, Int.ofNat 351334056, Int.ofNat 2370627463, Int.negSucc 675282774, Int.negSucc 1437952469, Int.negSucc 2383234771,
    Int.ofNat 6242233917, Int.negSucc 2438109816, Int.negSucc 3337164025, Int.ofNat 2617020137, Int.ofNat 1569920931, Int.negSucc 1838702867, Int.negSucc 787658832, Int.ofNat 1112587140,
    Int.ofNat 392407800, Int.negSucc 581996181, Int.negSucc 189714073, Int.ofNat 270881904, Int.ofNat 91485718, Int.negSucc 122993366, Int.negSucc 42974556, Int.ofNat 62849590,
    Int.ofNat 14609579, Int.negSucc 37752818, Int.ofNat 6678968, Int.ofNat 16275086, Int.negSucc 13808850, Int.ofNat 3051997, Int.ofNat 2928229, Int.negSucc 3481096,
    Int.ofNat 2101006, Int.negSucc 908964, Int.ofNat 309609, Int.negSucc 86648, Int.ofNat 20417, Int.negSucc 4117, Int.ofNat 719, Int.negSucc 109,
    Int.ofNat 14, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_btenc2_p4 : List (List Int) := [
  [
    Int.ofNat 429674835, Int.negSucc 37664981, Int.negSucc 714298270, Int.negSucc 66928260, Int.ofNat 719196063, Int.ofNat 175795984, Int.negSucc 664009442, Int.negSucc 234607592,
    Int.ofNat 655545981, Int.ofNat 355110023, Int.negSucc 563169304, Int.negSucc 457840689, Int.ofNat 553012713, Int.ofNat 438723723, Int.negSucc 303059579, Int.negSucc 840594173,
    Int.ofNat 409530082, Int.ofNat 1000720368, Int.negSucc 750717966, Int.negSucc 680226270, Int.ofNat 800268866, Int.ofNat 406107466, Int.negSucc 711512239, Int.negSucc 162250824,
    Int.ofNat 477061504, Int.ofNat 34677772, Int.negSucc 253477275, Int.ofNat 3779775, Int.ofNat 117603822, Int.negSucc 9810597, Int.negSucc 53013389, Int.ofNat 11046667,
    Int.ofNat 23917537, Int.negSucc 12947108, Int.negSucc 6285158, Int.ofNat 9722437, Int.negSucc 3760906, Int.negSucc 998759, Int.ofNat 2079208, Int.negSucc 1402716,
    Int.ofNat 628697, Int.negSucc 212315, Int.ofNat 56394, Int.negSucc 11892, Int.ofNat 1946, Int.negSucc 223, Int.ofNat 9, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 388299420, Int.ofNat 128776314, Int.ofNat 657430852, Int.negSucc 229041569, Int.negSucc 755079278, Int.ofNat 270850107, Int.ofNat 832291284, Int.negSucc 306506540,
    Int.negSucc 982224424, Int.ofNat 248127161, Int.ofNat 1095211530, Int.negSucc 76400179, Int.negSucc 1346285609, Int.ofNat 261401743, Int.ofNat 777255316, Int.ofNat 1463184885,
    Int.negSucc 3417502966, Int.ofNat 1206732122, Int.ofNat 1801374310, Int.negSucc 1295868822, Int.negSucc 835790545, Int.ofNat 837315664, Int.ofNat 469814755, Int.negSucc 488302605,
    Int.negSucc 269705170, Int.ofNat 258527308, Int.ofNat 141847084, Int.negSucc 124199501, Int.negSucc 69870645, Int.ofNat 58783974, Int.ofNat 33085939, Int.negSucc 31973342,
    Int.negSucc 12896261, Int.ofNat 21064485, Int.negSucc 1590799, Int.negSucc 10196876, Int.ofNat 7563811, Int.negSucc 1230808, Int.negSucc 1923274, Int.ofNat 2031471,
    Int.negSucc 1175887, Int.ofNat 495288, Int.negSucc 165143, Int.ofNat 45342, Int.negSucc 10488, Int.ofNat 2075, Int.negSucc 355, Int.ofNat 53,
    Int.negSucc 6, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 78076240, Int.negSucc 20302006, Int.ofNat 126622523, Int.ofNat 95931243, Int.negSucc 99621389, Int.negSucc 154914138, Int.ofNat 53671885, Int.ofNat 191811992,
    Int.negSucc 4975437, Int.negSucc 225480497, Int.negSucc 66593820, Int.ofNat 221374297, Int.ofNat 143060218, Int.negSucc 264656264, Int.negSucc 88669741, Int.negSucc 58461966,
    Int.ofNat 803420792, Int.negSucc 798763448, Int.negSucc 147803722, Int.ofNat 635631010, Int.negSucc 121314106, Int.negSucc 377449410, Int.ofNat 161284034, Int.ofNat 188378141,
    Int.negSucc 113925920, Int.negSucc 80822082, Int.ofNat 59548759, Int.ofNat 31624746, Int.negSucc 26334775, Int.negSucc 12163332, Int.ofNat 11461598, Int.ofNat 4504348,
    Int.negSucc 5767812, Int.negSucc 780597, Int.ofNat 2916283, Int.negSucc 979717, Int.negSucc 639745, Int.ofNat 745769, Int.negSucc 283964, Int.negSucc 17619,
    Int.ofNat 84349, Int.negSucc 57047, Int.ofNat 25000, Int.negSucc 8373, Int.ofNat 2278, Int.negSucc 520, Int.ofNat 101, Int.negSucc 17,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 221670016, Int.negSucc 54224970, Int.negSucc 373704698, Int.ofNat 68933943, Int.ofNat 407023722, Int.negSucc 65673215, Int.negSucc 424754220, Int.ofNat 66834052,
    Int.ofNat 473944155, Int.negSucc 27098120, Int.negSucc 497844782, Int.negSucc 51890700, Int.ofNat 588200998, Int.negSucc 24129652, Int.negSucc 327947170, Int.negSucc 688603479,
    Int.ofNat 1347791088, Int.negSucc 306004013, Int.negSucc 793564022, Int.ofNat 410410466, Int.ofNat 407021367, Int.negSucc 260736490, Int.negSucc 254474373, Int.ofNat 153106350,
    Int.ofNat 155773575, Int.negSucc 84856323, Int.negSucc 83590373, Int.ofNat 42919717, Int.ofNat 40841168, Int.negSucc 21419136, Int.negSucc 19235307, Int.ofNat 12579804,
    Int.ofNat 8078912, Int.negSucc 9226293, Int.negSucc 418088, Int.ofNat 5023000, Int.negSucc 3201958, Int.ofNat 274237, Int.ofNat 989041, Int.negSucc 923238,
    Int.ofNat 506269, Int.negSucc 205060, Int.ofNat 66075, Int.negSucc 17552, Int.ofNat 3924, Int.negSucc 748, Int.ofNat 123, Int.negSucc 17,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 88553512, Int.ofNat 37304804, Int.ofNat 151481944, Int.negSucc 74526403, Int.negSucc 179373120, Int.ofNat 96309658, Int.ofNat 206793876, Int.negSucc 111488394,
    Int.negSucc 251877268, Int.ofNat 103745445, Int.ofNat 292321752, Int.negSucc 60564521, Int.negSucc 371437310, Int.ofNat 119912019, Int.ofNat 206876468, Int.ofNat 397336412,
    Int.negSucc 1054317432, Int.ofNat 504844831, Int.ofNat 468577042, Int.negSucc 481218740, Int.negSucc 150198358, Int.ofNat 283564554, Int.ofNat 62214739, Int.negSucc 149044859,
    Int.negSucc 35103398, Int.ofNat 72871560, Int.ofNat 20584481, Int.negSucc 33464334, Int.negSucc 11442240, Int.ofNat 15488684, Int.ofNat 5836721, Int.negSucc 8212276,
    Int.negSucc 2121935, Int.ofNat 5139800, Int.negSucc 860341, Int.negSucc 2288960, Int.ofNat 1934711, Int.negSucc 426477, Int.negSucc 417253, Int.ofNat 497049,
    Int.negSucc 301301, Int.ofNat 130917, Int.negSucc 44764, Int.ofNat 12568, Int.negSucc 2969, Int.ofNat 599, Int.negSucc 104, Int.ofNat 16,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 34063452, Int.ofNat 24053, Int.ofNat 56352456, Int.ofNat 14680402, Int.negSucc 53334004, Int.negSucc 27246458, Int.ofNat 45249364, Int.ofNat 35038651,
    Int.negSucc 38768156, Int.negSucc 44921177, Int.ofNat 26085216, Int.ofNat 50603929, Int.negSucc 17118373, Int.negSucc 53810716, Int.ofNat 8941878, Int.ofNat 39884863,
    Int.ofNat 65678950, Int.negSucc 152834772, Int.ofNat 43584275, Int.ofNat 97546568, Int.negSucc 65477194, Int.negSucc 49741191, Int.ofNat 54388736, Int.ofNat 21172552,
    Int.negSucc 34190919, Int.negSucc 7381716, Int.ofNat 17462706, Int.ofNat 2211939, Int.negSucc 7891925, Int.negSucc 542334, Int.ofNat 3523746, Int.negSucc 117937,
    Int.negSucc 1656361, Int.ofNat 533046, Int.ofNat 573904, Int.negSucc 548557, Int.ofNat 110455, Int.ofNat 122281, Int.negSucc 125426, Int.ofNat 62643,
    Int.negSucc 19723, Int.ofNat 3433, Int.ofNat 229, Int.negSucc 414, Int.ofNat 176, Int.negSucc 51, Int.ofNat 11, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 55682560, Int.negSucc 13690101, Int.negSucc 94054403, Int.ofNat 16922123, Int.ofNat 101772667, Int.negSucc 16484904, Int.negSucc 106198753, Int.ofNat 16621717,
    Int.ofNat 117786011, Int.negSucc 7440804, Int.negSucc 123750915, Int.negSucc 11807035, Int.ofNat 146642702, Int.negSucc 8371705, Int.negSucc 79805882, Int.negSucc 173050080,
    Int.ofNat 344749747, Int.negSucc 89148515, Int.negSucc 197550842, Int.ofNat 116441235, Int.ofNat 91659468, Int.negSucc 71146136, Int.negSucc 53595004, Int.ofNat 38952157,
    Int.ofNat 32805946, Int.negSucc 20424768, Int.negSucc 17982278, Int.ofNat 10046090, Int.ofNat 8992505, Int.negSucc 4969842, Int.negSucc 4313589, Int.ofNat 2919772,
    Int.ofNat 1825876, Int.negSucc 2142953, Int.negSucc 76086, Int.ofNat 1163041, Int.negSucc 752667, Int.ofNat 70191, Int.ofNat 229185, Int.negSucc 216432,
    Int.ofNat 119342, Int.negSucc 48518, Int.ofNat 15674, Int.negSucc 4171, Int.ofNat 933, Int.negSucc 178, Int.ofNat 29, Int.negSucc 4,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 28924005, Int.ofNat 9350328, Int.ofNat 49210770, Int.negSucc 15370822, Int.negSucc 55147676, Int.ofNat 18478887, Int.ofNat 60289015, Int.negSucc 20632377,
    Int.negSucc 69786516, Int.ofNat 17107745, Int.ofNat 77156412, Int.negSucc 5644691, Int.negSucc 95209785, Int.ofNat 20503771, Int.ofNat 51337612, Int.ofNat 107836015,
    Int.negSucc 254484049, Int.ofNat 105264531, Int.ofNat 121176135, Int.negSucc 107579181, Int.negSucc 41906350, Int.ofNat 61639350, Int.ofNat 19988379, Int.negSucc 31413926,
    Int.negSucc 12323329, Int.ofNat 15311479, Int.ofNat 7260743, Int.negSucc 7148824, Int.negSucc 3908752, Int.ofNat 3408122, Int.ofNat 1960794, Int.negSucc 1903227,
    Int.negSucc 792561, Int.ofNat 1290386, Int.negSucc 96239, Int.negSucc 635851, Int.ofNat 475137, Int.negSucc 78869, Int.negSucc 120973, Int.ofNat 128897,
    Int.negSucc 75002, Int.ofNat 31713, Int.negSucc 10602, Int.ofNat 2915, Int.negSucc 674, Int.ofNat 133, Int.negSucc 22, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_btenc2_p5 : List (List Int) := [
  [
    Int.ofNat 5051619, Int.negSucc 2637705, Int.negSucc 8753285, Int.ofNat 5639014, Int.ofNat 10659348, Int.negSucc 7671611, Int.negSucc 12826466, Int.ofNat 8987384,
    Int.ofNat 16056718, Int.negSucc 8911297, Int.negSucc 19243633, Int.ofNat 6257034, Int.ofNat 25162215, Int.negSucc 10813299, Int.negSucc 13365306, Int.negSucc 26976488,
    Int.ofNat 78366710, Int.negSucc 45067601, Int.negSucc 29093168, Int.ofNat 39693040, Int.ofNat 4568318, Int.negSucc 21480357, Int.negSucc 37128, Int.ofNat 10275780,
    Int.ofNat 159389, Int.negSucc 4688188, Int.negSucc 417992, Int.ofNat 2083533, Int.ofNat 381830, Int.negSucc 957965, Int.negSucc 235538, Int.ofNat 505288,
    Int.ofNat 77079, Int.negSucc 307468, Int.ofNat 74913, Int.ofNat 128035, Int.negSucc 121466, Int.ofNat 32336, Int.ofNat 22594, Int.negSucc 30268,
    Int.ofNat 19093, Int.negSucc 8512, Int.ofNat 2970, Int.negSucc 848, Int.ofNat 203, Int.negSucc 41, Int.ofNat 7, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3945490, Int.negSucc 508584, Int.negSucc 6603472, Int.negSucc 199653, Int.ofNat 6701587, Int.ofNat 895648, Int.negSucc 6423944, Int.negSucc 1332664,
    Int.ofNat 6462292, Int.ofNat 2178415, Int.negSucc 5999772, Int.negSucc 3197783, Int.ofNat 6351915, Int.ofNat 2602557, Int.negSucc 3431517, Int.negSucc 8491872,
    Int.ofNat 9121487, Int.ofNat 5198016, Int.negSucc 10174777, Int.negSucc 527695, Int.ofNat 7022615, Int.negSucc 447473, Int.negSucc 4681161, Int.ofNat 561604,
    Int.ofNat 2812585, Int.negSucc 445936, Int.negSucc 1461474, Int.ofNat 271494, Int.ofNat 690026, Int.negSucc 154715, Int.negSucc 319843, Int.ofNat 109816,
    Int.ofNat 143990, Int.negSucc 101634, Int.negSucc 30459, Int.ofNat 67743, Int.negSucc 31889, Int.negSucc 3570, Int.ofNat 14238, Int.negSucc 10669,
    Int.ofNat 5133, Int.negSucc 1850, Int.ofNat 527, Int.negSucc 121, Int.ofNat 22, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4333162, Int.ofNat 973919, Int.ofNat 7321757, Int.negSucc 988507, Int.negSucc 7772970, Int.ofNat 845239, Int.ofNat 7988772, Int.negSucc 749714,
    Int.negSucc 8662158, Int.ofNat 57965, Int.ofNat 8932083, Int.ofNat 1315079, Int.negSucc 10462426, Int.ofNat 171175, Int.ofNat 5512162, Int.ofNat 12700429,
    Int.negSucc 24151212, Int.ofNat 5617943, Int.ofNat 14314044, Int.negSucc 8296444, Int.negSucc 6289947, Int.ofNat 4961580, Int.ofNat 3489504, Int.negSucc 2552862,
    Int.negSucc 2145050, Int.ofNat 1277979, Int.ofNat 1201336, Int.negSucc 618109, Int.negSucc 612720, Int.ofNat 307891, Int.ofNat 298937, Int.negSucc 186015,
    Int.negSucc 129884, Int.ofNat 141851, Int.ofNat 9432, Int.negSucc 79643, Int.ofNat 49802, Int.negSucc 3654, Int.negSucc 15913, Int.ofNat 14622,
    Int.negSucc 7954, Int.ofNat 3197, Int.negSucc 1021, Int.ofNat 268, Int.negSucc 59, Int.ofNat 11, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2536974, Int.negSucc 605744, Int.negSucc 4295828, Int.ofNat 671000, Int.ofNat 4576415, Int.negSucc 644817, Int.negSucc 4744486, Int.ofNat 618205,
    Int.ofNat 5177333, Int.negSucc 245883, Int.negSucc 5396918, Int.negSucc 567092, Int.ofNat 6390885, Int.negSucc 391888, Int.negSucc 3318335, Int.negSucc 7725084,
    Int.ofNat 15431396, Int.negSucc 4480169, Int.negSucc 8562393, Int.ofNat 5817376, Int.ofNat 3344187, Int.negSucc 3341494, Int.negSucc 1718575, Int.ofNat 1638980,
    Int.ofNat 1071585, Int.negSucc 785960, Int.negSucc 621906, Int.ofNat 370948, Int.ofNat 327216, Int.negSucc 182971, Int.negSucc 162899, Int.ofNat 109683,
    Int.ofNat 70786, Int.negSucc 82508, Int.negSucc 3298, Int.ofNat 45487, Int.negSucc 29474, Int.ofNat 2738, Int.ofNat 9039, Int.negSucc 8546,
    Int.ofNat 4716, Int.negSucc 1917, Int.ofNat 618, Int.negSucc 164, Int.ofNat 36, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1119543, Int.ofNat 262450, Int.ofNat 1896613, Int.negSucc 275958, Int.negSucc 2009335, Int.ofNat 259707, Int.ofNat 2075978, Int.negSucc 241451,
    Int.negSucc 2251105, Int.ofNat 81371, Int.ofNat 2336462, Int.ofNat 267687, Int.negSucc 2761782, Int.ofNat 155315, Int.ofNat 1413101, Int.ofNat 3368441,
    Int.negSucc 6687484, Int.ofNat 1960970, Int.ofNat 3701055, Int.negSucc 2575305, Int.negSucc 1378194, Int.ofNat 1457158, Int.ofNat 677618, Int.negSucc 692635,
    Int.negSucc 426015, Int.ofNat 323044, Int.ofNat 252508, Int.negSucc 150537, Int.negSucc 135124, Int.ofNat 74337, Int.ofNat 68074, Int.negSucc 45039,
    Int.negSucc 29898, Int.ofNat 34325, Int.ofNat 1601, Int.negSucc 19108, Int.ofNat 12310, Int.negSucc 1100, Int.negSucc 3813, Int.ofNat 3589,
    Int.negSucc 1976, Int.ofNat 801, Int.negSucc 258, Int.ofNat 68, Int.negSucc 15, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 407412, Int.negSucc 90433, Int.negSucc 690003, Int.ofNat 83364, Int.ofNat 724105, Int.negSucc 70881, Int.negSucc 741487, Int.ofNat 58740,
    Int.ofNat 794201, Int.negSucc 370, Int.negSucc 814933, Int.negSucc 121024, Int.ofNat 955762, Int.negSucc 26393, Int.negSucc 481409, Int.negSucc 1183600,
    Int.ofNat 2276821, Int.negSucc 618126, Int.negSucc 1295462, Int.ofNat 872787, Int.ofNat 476617, Int.negSucc 491183, Int.negSucc 228225, Int.ofNat 226778,
    Int.ofNat 143740, Int.negSucc 102975, Int.negSucc 86154, Int.ofNat 47481, Int.ofNat 46511, Int.negSucc 23592, Int.negSucc 23611, Int.ofNat 14605,
    Int.ofNat 10536, Int.negSucc 11446, Int.negSucc 807, Int.ofNat 6528, Int.negSucc 4095, Int.ofNat 303, Int.ofNat 1315, Int.negSucc 1212,
    Int.ofNat 660, Int.negSucc 265, Int.ofNat 84, Int.negSucc 22, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 126968, Int.ofNat 26122, Int.ofNat 214893, Int.negSucc 19284, Int.negSucc 222982, Int.ofNat 12634, Int.ofNat 225672, Int.negSucc 6691,
    Int.negSucc 237945, Int.negSucc 11797, Int.ofNat 240326, Int.ofNat 47611, Int.negSucc 278547, Int.negSucc 4684, Int.ofNat 137940, Int.ofNat 351661,
    Int.negSucc 644099, Int.ofNat 149053, Int.ofNat 384910, Int.negSucc 241752, Int.negSucc 143090, Int.ofNat 136263, Int.ofNat 67487, Int.negSucc 60985,
    Int.negSucc 42323, Int.ofNat 26849, Int.ofNat 25461, Int.negSucc 12236, Int.negSucc 13793, Int.ofNat 6143, Int.ofNat 7037, Int.negSucc 3928,
    Int.negSucc 3198, Int.ofNat 3207, Int.ofNat 344, Int.negSucc 1894, Int.ofNat 1139, Int.negSucc 56, Int.negSucc 386, Int.ofNat 344,
    Int.negSucc 184, Int.ofNat 73, Int.negSucc 23, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 34531, Int.negSucc 6501, Int.negSucc 58394, Int.ofNat 3313, Int.ofNat 59883, Int.negSucc 687, Int.negSucc 59825, Int.negSucc 1552,
    Int.ofNat 61983, Int.ofNat 6694, Int.negSucc 61453, Int.negSucc 15876, Int.ofNat 70189, Int.ofNat 5125, Int.negSucc 34128, Int.negSucc 90590,
    Int.ofNat 155811, Int.negSucc 27204, Int.negSucc 99471, Int.ofNat 56458, Int.ofNat 37889, Int.negSucc 32081, Int.negSucc 17723, Int.ofNat 13849,
    Int.ofNat 11015, Int.negSucc 5860, Int.negSucc 6616, Int.ofNat 2629, Int.ofNat 3584, Int.negSucc 1341, Int.negSucc 1834, Int.ofNat 898,
    Int.ofNat 850, Int.negSucc 774, Int.negSucc 120, Int.ofNat 477, Int.negSucc 272, Int.ofNat 4, Int.ofNat 98, Int.negSucc 84,
    Int.ofNat 44, Int.negSucc 17, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_btenc2_p6 : List (List Int) := [
  [
    Int.negSucc 8280, Int.ofNat 1416, Int.ofNat 13989, Int.negSucc 342, Int.negSucc 14182, Int.negSucc 480, Int.ofNat 13983, Int.ofNat 1164,
    Int.negSucc 14227, Int.negSucc 2426, Int.ofNat 13824, Int.ofNat 4500, Int.negSucc 15528, Int.negSucc 2145, Int.ofNat 7403, Int.ofNat 20528,
    Int.negSucc 32770, Int.ofNat 3306, Int.ofNat 22666, Int.negSucc 11300, Int.negSucc 8914, Int.ofNat 6519, Int.ofNat 4151, Int.negSucc 2692,
    Int.negSucc 2549, Int.ofNat 1078, Int.ofNat 1523, Int.negSucc 472, Int.negSucc 823, Int.ofNat 246, Int.ofNat 422, Int.negSucc 176,
    Int.negSucc 199, Int.ofNat 163, Int.ofNat 35, Int.negSucc 105, Int.ofNat 56, Int.ofNat 1, Int.negSucc 22, Int.ofNat 18,
    Int.negSucc 9, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1760, Int.negSucc 273, Int.negSucc 2972, Int.negSucc 16, Int.ofNat 2981, Int.ofNat 230, Int.negSucc 2902, Int.negSucc 404,
    Int.ofNat 2899, Int.ofNat 679, Int.negSucc 2759, Int.negSucc 1095, Int.ofNat 3044, Int.ofNat 639, Int.negSucc 1421, Int.negSucc 4127,
    Int.ofNat 6052, Int.negSucc 54, Int.negSucc 4590, Int.ofNat 1953, Int.ofNat 1870, Int.negSucc 1154, Int.negSucc 868, Int.ofNat 449,
    Int.ofNat 526, Int.negSucc 165, Int.negSucc 312, Int.ofNat 69, Int.ofNat 168, Int.negSucc 37, Int.negSucc 86, Int.ofNat 30,
    Int.ofNat 41, Int.negSucc 30, Int.negSucc 8, Int.ofNat 20, Int.negSucc 10, Int.negSucc 0, Int.ofNat 4, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 333, Int.ofNat 46, Int.ofNat 562, Int.ofNat 18, Int.negSucc 558, Int.negSucc 65, Int.ofNat 536, Int.ofNat 103,
    Int.negSucc 527, Int.negSucc 156, Int.ofNat 491, Int.ofNat 231, Int.negSucc 531, Int.negSucc 152, Int.ofNat 242, Int.ofNat 739,
    Int.negSucc 986, Int.negSucc 102, Int.ofNat 829, Int.negSucc 291, Int.negSucc 350, Int.ofNat 178, Int.ofNat 162, Int.negSucc 64,
    Int.negSucc 96, Int.ofNat 20, Int.ofNat 57, Int.negSucc 8, Int.negSucc 30, Int.ofNat 4, Int.ofNat 15, Int.negSucc 4,
    Int.negSucc 7, Int.ofNat 5, Int.ofNat 1, Int.negSucc 3, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 56, Int.negSucc 7, Int.negSucc 94, Int.negSucc 5, Int.ofNat 93, Int.ofNat 14, Int.negSucc 88, Int.negSucc 21,
    Int.ofNat 85, Int.ofNat 30, Int.negSucc 78, Int.negSucc 42, Int.ofNat 83, Int.ofNat 30, Int.negSucc 37, Int.negSucc 118,
    Int.ofNat 142, Int.ofNat 34, Int.negSucc 134, Int.ofNat 37, Int.ofNat 58, Int.negSucc 24, Int.negSucc 27, Int.ofNat 7,
    Int.ofNat 15, Int.negSucc 1, Int.negSucc 9, Int.ofNat 0, Int.ofNat 5, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8, Int.ofNat 0, Int.ofNat 14, Int.ofNat 1, Int.negSucc 13, Int.negSucc 2, Int.ofNat 13, Int.ofNat 3,
    Int.negSucc 12, Int.negSucc 5, Int.ofNat 11, Int.ofNat 6, Int.negSucc 11, Int.negSucc 5, Int.ofNat 5, Int.ofNat 17,
    Int.negSucc 18, Int.negSucc 7, Int.ofNat 19, Int.negSucc 4, Int.negSucc 8, Int.ofNat 2, Int.ofNat 4, Int.negSucc 0,
    Int.negSucc 2, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.ofNat 1, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 2,
    Int.ofNat 2, Int.ofNat 1, Int.negSucc 2, Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_btenc2_p7 : List (List Int) := [
  [
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_btenc2_p8 : List (List Int) := [
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_btenc2_p9 : List (List Int) := [
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def st_LL_btenc2_M : List (List Int) := st_LL_btenc2_p0 ++ st_LL_btenc2_p1 ++ st_LL_btenc2_p2 ++ st_LL_btenc2_p3 ++ st_LL_btenc2_p4 ++ st_LL_btenc2_p5 ++ st_LL_btenc2_p6 ++ st_LL_btenc2_p7 ++ st_LL_btenc2_p8 ++ st_LL_btenc2_p9
def st_LL_btenc2 : List (List Int) × Nat := (st_LL_btenc2_M, 9985527)
theorem cert_LL_btenc2 :
    bTube2DEq (fStageBTenChunk true true 8 4 raw_sep_bL_cL_2a_uvs raw_sep_bL_cL_2a_uvs)
      st_LL_btenc2 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
