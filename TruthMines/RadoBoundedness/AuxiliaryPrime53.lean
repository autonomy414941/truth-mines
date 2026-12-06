import TruthMines.RadoBoundedness.AuxiliaryDigitCertificate

/-! First-digit certificates for the auxiliary prime 53. -/

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 0

namespace TruthMines.RadoBoundedness.AuxiliaryDigitCertificate

private def digitRow0 : CheckedRow 53 :=
  ⟨⟨1,1,0x195737764789320540524399902a050288611142619298684020⟩, by decide +kernel⟩

private def digitRow1 : CheckedRow 53 :=
  ⟨⟨1,2,0xa5813528178580947210a4321601316006a76721983420a5a42⟩, by decide +kernel⟩

private def digitRow2 : CheckedRow 53 :=
  ⟨⟨1,3,0x87007093127049136203714770191156a9405483504a22369486⟩, by decide +kernel⟩

private def digitRow3 : CheckedRow 53 :=
  ⟨⟨1,4,0x3822401421317140150369277a554460798210828508663069a6⟩, by decide +kernel⟩

private def digitRow4 : CheckedRow 53 :=
  ⟨⟨1,5,0x7353a9864a045319a4778262715289023022541118322610765⟩, by decide +kernel⟩

private def digitRow5 : CheckedRow 53 :=
  ⟨⟨1,6,0x86366601264a479431387121317087223099951008849574264a⟩, by decide +kernel⟩

private def digitRow6 : CheckedRow 53 :=
  ⟨⟨1,7,0x361282311a3937152615aa400302697006918248463474303428⟩, by decide +kernel⟩

private def digitRow7 : CheckedRow 53 :=
  ⟨⟨1,8,0x3890082339174008193946751135a0068522266aa51807671421⟩, by decide +kernel⟩

private def digitRow8 : CheckedRow 53 :=
  ⟨⟨1,9,0x4aa3005a51307a28127653361608041704701485642092884632⟩, by decide +kernel⟩

private def digitRow9 : CheckedRow 53 :=
  ⟨⟨1,10,0x791730059884161028295a7472a0326369073512364215320a01⟩, by decide +kernel⟩

private def digitRow10 : CheckedRow 53 :=
  ⟨⟨1,11,0x702410172393a20415039954aa7763711820655221139086aa65⟩, by decide +kernel⟩

private def digitRow11 : CheckedRow 53 :=
  ⟨⟨1,12,0x4707033341444562103576912a0566183043012322760a158926⟩, by decide +kernel⟩

private def digitRow12 : CheckedRow 53 :=
  ⟨⟨1,13,0x246a3813460185a49825009330632391531401910216142a592⟩, by decide +kernel⟩

private def digitRow13 : CheckedRow 53 :=
  ⟨⟨1,14,0x3a1013a6864660155241550031769540a0721094223772a34975⟩, by decide +kernel⟩

private def digitRow14 : CheckedRow 53 :=
  ⟨⟨1,15,0x6650160783041722023a0873aa1826095845a41427a153261337⟩, by decide +kernel⟩

private def digitRow15 : CheckedRow 53 :=
  ⟨⟨1,16,0x865820704118302a702673384a809a1640154656927121234133⟩, by decide +kernel⟩

private def digitRow16 : CheckedRow 53 :=
  ⟨⟨1,17,0x2469a0114337522411584a986530711206a6850347070636a120⟩, by decide +kernel⟩

private def digitRow17 : CheckedRow 53 :=
  ⟨⟨1,18,0x6a00456851153403994350016a3174227323160818a294028122⟩, by decide +kernel⟩

private def digitRow18 : CheckedRow 53 :=
  ⟨⟨1,19,0x624420866036351130760a14819a3521702083a55789719a2508⟩, by decide +kernel⟩

private def digitRow19 : CheckedRow 53 :=
  ⟨⟨1,20,0x633558402702677181a1829402537234a1534a071689902a1003⟩, by decide +kernel⟩

private def digitRow20 : CheckedRow 53 :=
  ⟨⟨1,21,0x491321428100132181286557629053102653490a748448060a13⟩, by decide +kernel⟩

private def digitRow21 : CheckedRow 53 :=
  ⟨⟨1,22,0x47268011389240953287591572637a0641308723035106a44706⟩, by decide +kernel⟩

private def digitRow22 : CheckedRow 53 :=
  ⟨⟨1,23,0x868a5a03a6729411347a93325324411110202536040425096087⟩, by decide +kernel⟩

private def digitRow23 : CheckedRow 53 :=
  ⟨⟨1,24,0x2957024780653475401891a01027736064530227313081a62217⟩, by decide +kernel⟩

private def digitRow24 : CheckedRow 53 :=
  ⟨⟨1,25,0x306a44261a72a650818701015391a5992650400325153724373⟩, by decide +kernel⟩

private def digitRow25 : CheckedRow 53 :=
  ⟨⟨1,26,0x687526334624220121877150405a819013a0947316a520334539⟩, by decide +kernel⟩

private def digitRow26 : CheckedRow 53 :=
  ⟨⟨1,27,0x140424050890633a5948361925813357a214246711023a703626⟩, by decide +kernel⟩

private def digitRow27 : CheckedRow 53 :=
  ⟨⟨1,28,0x224864a06a1a2330140647933800819251235013395214737057⟩, by decide +kernel⟩

private def digitRow28 : CheckedRow 53 :=
  ⟨⟨1,29,0x240200173070798a9164158049352162326211034535124a4563⟩, by decide +kernel⟩

private def digitRow29 : CheckedRow 53 :=
  ⟨⟨1,30,0x317a8478361584060620593463081221340aa2a242136479803⟩, by decide +kernel⟩

private def digitRow30 : CheckedRow 53 :=
  ⟨⟨1,31,0x91a62042108610325997301329746a591731856303a247674240⟩, by decide +kernel⟩

private def digitRow31 : CheckedRow 53 :=
  ⟨⟨1,32,0xa849936075252109123000a62547a42378583173459292588611⟩, by decide +kernel⟩

private def digitRow32 : CheckedRow 53 :=
  ⟨⟨1,33,0x91089495a5010a232038264114205175743113543770862aa260⟩, by decide +kernel⟩

private def digitRow33 : CheckedRow 53 :=
  ⟨⟨1,34,0x8847061297a12983a5104110034215a156a34600034736422872⟩, by decide +kernel⟩

private def digitRow34 : CheckedRow 53 :=
  ⟨⟨1,35,0x26aa20083801491811081102534204a7132333280394545a5147⟩, by decide +kernel⟩

private def digitRow35 : CheckedRow 53 :=
  ⟨⟨1,36,0x629340118070742a4a3a882a3200230750194721719483135513⟩, by decide +kernel⟩

private def digitRow36 : CheckedRow 53 :=
  ⟨⟨1,37,0x72030360a1902a15724034556a2249311854870580461a479109⟩, by decide +kernel⟩

private def digitRow37 : CheckedRow 53 :=
  ⟨⟨1,38,0x670742866181712093a74a1131a59a0258609425492093126363⟩, by decide +kernel⟩

private def digitRow38 : CheckedRow 53 :=
  ⟨⟨1,39,0x38425a4276a22453041906107356303428011759a78510405361⟩, by decide +kernel⟩

private def digitRow39 : CheckedRow 53 :=
  ⟨⟨1,40,0x4362564443021164339a312009069156201960000a12232635a8⟩, by decide +kernel⟩

private def digitRow40 : CheckedRow 53 :=
  ⟨⟨1,41,0x212a006191093368132619702510168900045265444195892a36⟩, by decide +kernel⟩

private def digitRow41 : CheckedRow 53 :=
  ⟨⟨1,42,0x2131a4292a79a30057843341901a461920518508361440329654⟩, by decide +kernel⟩

private def digitRow42 : CheckedRow 53 :=
  ⟨⟨1,43,0x5691001370402a2435234835a0667a307368619523111a656209⟩, by decide +kernel⟩

private def digitRow43 : CheckedRow 53 :=
  ⟨⟨1,44,0x819132729284147a7a15153a5270023593048272905453104530⟩, by decide +kernel⟩

private def digitRow44 : CheckedRow 53 :=
  ⟨⟨1,45,0x348a471021a5959673997231903871668611451a302322003550⟩, by decide +kernel⟩

private def digitRow45 : CheckedRow 53 :=
  ⟨⟨1,46,0x694a512274700815787601041404582401220338631075236343⟩, by decide +kernel⟩

private def digitRow46 : CheckedRow 53 :=
  ⟨⟨1,47,0x23771914373118a2492556a018a020a54009347602358941718⟩, by decide +kernel⟩

private def digitRow47 : CheckedRow 53 :=
  ⟨⟨1,48,0x4201591579048457365a034a429660581401a23a3322991a3106⟩, by decide +kernel⟩

private def digitRow48 : CheckedRow 53 :=
  ⟨⟨1,49,0x11a2048046487977126204563231383782391059a290aaa4321⟩, by decide +kernel⟩

private def digitRow49 : CheckedRow 53 :=
  ⟨⟨1,50,0x4302581532290213506593820a95308812416054636642743187⟩, by decide +kernel⟩

private def digitRow50 : CheckedRow 53 :=
  ⟨⟨2,3,0x313781662193420003462752816271a3005aa57692549744a900⟩, by decide +kernel⟩

private def digitRow51 : CheckedRow 53 :=
  ⟨⟨2,4,0x9467652861a75432a3527a1231130386aa789150004a05495602⟩, by decide +kernel⟩

private def digitRow52 : CheckedRow 53 :=
  ⟨⟨2,5,0x9315467543189645923a315a776229a2a2103064380785600189⟩, by decide +kernel⟩

private def digitRow53 : CheckedRow 53 :=
  ⟨⟨2,6,0x8a344038087036328011a560524773165a4710a3918532592619⟩, by decide +kernel⟩

private def digitRow54 : CheckedRow 53 :=
  ⟨⟨2,7,0x8a021250320a74151704683016085931a4104362596a45362198⟩, by decide +kernel⟩

private def digitRow55 : CheckedRow 53 :=
  ⟨⟨2,8,0x16254187239595376a42479140553205281a30a47a880a960309⟩, by decide +kernel⟩

private def digitRow56 : CheckedRow 53 :=
  ⟨⟨2,9,0xa71423243210731a258245640931176a9650700452a279663894⟩, by decide +kernel⟩

private def digitRow57 : CheckedRow 53 :=
  ⟨⟨2,10,0x320497432179556682a8905418986a0a9336617521a474301307⟩, by decide +kernel⟩

private def digitRow58 : CheckedRow 53 :=
  ⟨⟨2,11,0x1145303620705aa4978731241326612a42708585760869733599⟩, by decide +kernel⟩

private def digitRow59 : CheckedRow 53 :=
  ⟨⟨2,12,0x9337268355a38140016172910734a9429483156624561807a502⟩, by decide +kernel⟩

private def digitRow60 : CheckedRow 53 :=
  ⟨⟨2,13,0x59113a4756832382756848145200a50a379366a0231909471147⟩, by decide +kernel⟩

private def digitRow61 : CheckedRow 53 :=
  ⟨⟨2,14,0xa4607a12552269276548a680592103949738305111363487043a⟩, by decide +kernel⟩

private def digitRow62 : CheckedRow 53 :=
  ⟨⟨2,15,0x68024053a7a98a537417988614239049846132512015592367⟩, by decide +kernel⟩

private def digitRow63 : CheckedRow 53 :=
  ⟨⟨2,16,0x153192335820044a408541549a3472816297a06902628a217667⟩, by decide +kernel⟩

private def digitRow64 : CheckedRow 53 :=
  ⟨⟨2,17,0x45396a272102007568399712a9523688311804140a534267a479⟩, by decide +kernel⟩

private def digitRow65 : CheckedRow 53 :=
  ⟨⟨2,18,0x300743970230626360215aa21139585a16279002a52143914484⟩, by decide +kernel⟩

private def digitRow66 : CheckedRow 53 :=
  ⟨⟨2,19,0x774958a9246963a629745060925425881310aa83a61731710008⟩, by decide +kernel⟩

private def digitRow67 : CheckedRow 53 :=
  ⟨⟨2,20,0x231183151689900823a497457a194805036204437966592527aa⟩, by decide +kernel⟩

private def digitRow68 : CheckedRow 53 :=
  ⟨⟨2,21,0x523703531980322676967638a3904a1881054215044521a76a90⟩, by decide +kernel⟩

private def digitRow69 : CheckedRow 53 :=
  ⟨⟨2,22,0x12694072378478a21a85175a5233203a9270418a690139845600⟩, by decide +kernel⟩

private def digitRow70 : CheckedRow 53 :=
  ⟨⟨2,23,0xa51293717492a5000383834205876442179651340a6182708a69⟩, by decide +kernel⟩

private def digitRow71 : CheckedRow 53 :=
  ⟨⟨2,24,0x12a349046a857318643345829895742522a7013030a190467156⟩, by decide +kernel⟩

private def digitRow72 : CheckedRow 53 :=
  ⟨⟨2,25,0x8a95485790315469581176936231635042102687aa294a051204⟩, by decide +kernel⟩

private def digitRow73 : CheckedRow 53 :=
  ⟨⟨2,26,0x50838a882a1391198103659224702a0353464546074957613828⟩, by decide +kernel⟩

private def digitRow74 : CheckedRow 53 :=
  ⟨⟨2,28,0x7325117250644a8817737902535823176a801834429920944066⟩, by decide +kernel⟩

private def digitRow75 : CheckedRow 53 :=
  ⟨⟨2,29,0x95375911646a0234a85213749529014168a507320687104a3428⟩, by decide +kernel⟩

private def digitRow76 : CheckedRow 53 :=
  ⟨⟨2,30,0x61250547960904335268707a02747144a95133851836128162a5⟩, by decide +kernel⟩

private def digitRow77 : CheckedRow 53 :=
  ⟨⟨2,31,0x14025474096636a32a978559307091187538562a04201741724a⟩, by decide +kernel⟩

private def digitRow78 : CheckedRow 53 :=
  ⟨⟨2,32,0x917a39a8a8921885703546661222037a0074081135a245132064⟩, by decide +kernel⟩

private def digitRow79 : CheckedRow 53 :=
  ⟨⟨2,33,0x841290415905115687398a84350602a033703698631415a22279⟩, by decide +kernel⟩

private def digitRow80 : CheckedRow 53 :=
  ⟨⟨2,34,0x20a4504220845622378367868a9723a9653147a035817991411⟩, by decide +kernel⟩

private def digitRow81 : CheckedRow 53 :=
  ⟨⟨2,35,0x42200153765718921083a0343695412892965843a164724a6a71⟩, by decide +kernel⟩

private def digitRow82 : CheckedRow 53 :=
  ⟨⟨2,36,0x7506907a0080a1211676643a2349267a5351441230a975398482⟩, by decide +kernel⟩

private def digitRow83 : CheckedRow 53 :=
  ⟨⟨2,37,0x6020146a71748a5a597336198902604893531a70223a4865951⟩, by decide +kernel⟩

private def digitRow84 : CheckedRow 53 :=
  ⟨⟨2,38,0x31518a13708740a68042922763943172a15968a46552685653⟩, by decide +kernel⟩

private def digitRow85 : CheckedRow 53 :=
  ⟨⟨2,39,0x3a5a83093882008134220057641793517142564197a622a67505⟩, by decide +kernel⟩

private def digitRow86 : CheckedRow 53 :=
  ⟨⟨2,40,0x17006a6832014646519574239670581587a3a171503292834249⟩, by decide +kernel⟩

private def digitRow87 : CheckedRow 53 :=
  ⟨⟨2,41,0x4a46553067554307451012479992a808a60721681a2124381330⟩, by decide +kernel⟩

private def digitRow88 : CheckedRow 53 :=
  ⟨⟨2,42,0xa44601607099aa69105368943580340527127514571232826289⟩, by decide +kernel⟩

private def digitRow89 : CheckedRow 53 :=
  ⟨⟨2,43,0x61a45047500102405a3931784716a12295a93306176987828824⟩, by decide +kernel⟩

private def digitRow90 : CheckedRow 53 :=
  ⟨⟨2,44,0xa7003916840291086577604a41621988269a15a32a1323375754⟩, by decide +kernel⟩

private def digitRow91 : CheckedRow 53 :=
  ⟨⟨2,45,0x3599240607477298a03624a35042a11123a58256651808091743⟩, by decide +kernel⟩

private def digitRow92 : CheckedRow 53 :=
  ⟨⟨2,46,0x40009362835a79374021291659a36742a2251397a47814811025⟩, by decide +kernel⟩

private def digitRow93 : CheckedRow 53 :=
  ⟨⟨2,47,0x5943436aa117822120189675a27564820531583869697404230⟩, by decide +kernel⟩

private def digitRow94 : CheckedRow 53 :=
  ⟨⟨2,48,0x89430aa154142322526900121a49517763856268913580700347⟩, by decide +kernel⟩

private def digitRow95 : CheckedRow 53 :=
  ⟨⟨2,49,0x75869784500074953a268638a13227214a9438425a1110450136⟩, by decide +kernel⟩

private def digitRow96 : CheckedRow 53 :=
  ⟨⟨3,4,0x67870520543772289160a6350a27854669832440121131a30489⟩, by decide +kernel⟩

private def digitRow97 : CheckedRow 53 :=
  ⟨⟨3,5,0x51a85267669840a8504a337871123003a9968110584247592346⟩, by decide +kernel⟩

private def digitRow98 : CheckedRow 53 :=
  ⟨⟨3,7,0x25509711422346936aa5101066523287430a3543927478010506⟩, by decide +kernel⟩

private def digitRow99 : CheckedRow 53 :=
  ⟨⟨3,8,0xa2531a7990688a6438277045459900511856893622a122943071⟩, by decide +kernel⟩

private def digitRow100 : CheckedRow 53 :=
  ⟨⟨3,9,0x72321147613196864521405100a81835590268013379a7019042⟩, by decide +kernel⟩

private def digitRow101 : CheckedRow 53 :=
  ⟨⟨3,10,0x32859a91a0a094321a160270a275887443666049324584183175⟩, by decide +kernel⟩

private def digitRow102 : CheckedRow 53 :=
  ⟨⟨3,11,0x48a7952037450224a719523176934215198087095806a7610aa6⟩, by decide +kernel⟩

private def digitRow103 : CheckedRow 53 :=
  ⟨⟨3,12,0x682360284214153a9819930a632126a77541a315847340017056⟩, by decide +kernel⟩

private def digitRow104 : CheckedRow 53 :=
  ⟨⟨3,13,0x486890269620943045334782752142a161507a701a55380a1394⟩, by decide +kernel⟩

private def digitRow105 : CheckedRow 53 :=
  ⟨⟨3,14,0x28400946516a97584750354903181330934a5760272852a61602⟩, by decide +kernel⟩

private def digitRow106 : CheckedRow 53 :=
  ⟨⟨3,15,0x3304432971756aa27a0084214587859932269768500361081143⟩, by decide +kernel⟩

private def digitRow107 : CheckedRow 53 :=
  ⟨⟨3,16,0x651a03a06128781aa9267072677314383554012990a394454353⟩, by decide +kernel⟩

private def digitRow108 : CheckedRow 53 :=
  ⟨⟨3,17,0x9055046769519326aa208a284705821102a31231884173647493⟩, by decide +kernel⟩

private def digitRow109 : CheckedRow 53 :=
  ⟨⟨3,19,0x20aa5978320069361183083154a7014826328461075451701534⟩, by decide +kernel⟩

private def digitRow110 : CheckedRow 53 :=
  ⟨⟨3,20,0x216245a02a38756a474115896317a71980420987063519230845⟩, by decide +kernel⟩

private def digitRow111 : CheckedRow 53 :=
  ⟨⟨3,21,0x37aa2979312836532a411151004455662547293a876006887043⟩, by decide +kernel⟩

private def digitRow112 : CheckedRow 53 :=
  ⟨⟨3,22,0x69a084a8083039626818a7260435532711957502167591794422⟩, by decide +kernel⟩

private def digitRow113 : CheckedRow 53 :=
  ⟨⟨3,23,0x9a34309148a1757862471446328955a302a861201672506a9570⟩, by decide +kernel⟩

private def digitRow114 : CheckedRow 53 :=
  ⟨⟨3,24,0x59933148a87a52560196a4107406738106657421231285043872⟩, by decide +kernel⟩

private def digitRow115 : CheckedRow 53 :=
  ⟨⟨3,25,0x17a033237860147638a0836a35521161499205a8679425528041⟩, by decide +kernel⟩

private def digitRow116 : CheckedRow 53 :=
  ⟨⟨3,26,0xa8a1656008229781718059051346532a8467694a974039314237⟩, by decide +kernel⟩

private def digitRow117 : CheckedRow 53 :=
  ⟨⟨3,29,0x25201a79114a253400896638954062761291a537368831403757⟩, by decide +kernel⟩

private def digitRow118 : CheckedRow 53 :=
  ⟨⟨3,30,0x964501aa3a724029a4557688391300271764a841681503263186⟩, by decide +kernel⟩

private def digitRow119 : CheckedRow 53 :=
  ⟨⟨3,31,0x91150a3338725891601a72096499241a034872564305a861702a⟩, by decide +kernel⟩

private def digitRow120 : CheckedRow 53 :=
  ⟨⟨3,32,0xa804514169626742402330688193307059412306225751a5a187⟩, by decide +kernel⟩

private def digitRow121 : CheckedRow 53 :=
  ⟨⟨3,33,0x67914a88a14521a1806a5690346907472a226892a50147313513⟩, by decide +kernel⟩

private def digitRow122 : CheckedRow 53 :=
  ⟨⟨3,34,0x397a816515807a247023941159a7063432229758143650368a01⟩, by decide +kernel⟩

private def digitRow123 : CheckedRow 53 :=
  ⟨⟨3,35,0x446a2a949758237a187050293415a003071017a4966257256843⟩, by decide +kernel⟩

private def digitRow124 : CheckedRow 53 :=
  ⟨⟨3,36,0x62387361a253074595927450807609a10a4a6530392143028411⟩, by decide +kernel⟩

private def digitRow125 : CheckedRow 53 :=
  ⟨⟨3,37,0x679a78a818431723523003a94a90607145238081254621359566⟩, by decide +kernel⟩

private def digitRow126 : CheckedRow 53 :=
  ⟨⟨3,38,0x8312401006839651a399745a211476890227736568a28335404⟩, by decide +kernel⟩

private def digitRow127 : CheckedRow 53 :=
  ⟨⟨3,39,0x31320a2271658181624a7591327464400709736aa4955583a260⟩, by decide +kernel⟩

private def digitRow128 : CheckedRow 53 :=
  ⟨⟨3,40,0x25056348870567713103356127a21240991210a344069a987952⟩, by decide +kernel⟩

private def digitRow129 : CheckedRow 53 :=
  ⟨⟨3,41,0xa0906804453398a9921944855776023724017a0186a63061a125⟩, by decide +kernel⟩

private def digitRow130 : CheckedRow 53 :=
  ⟨⟨3,42,0x915940848171a6309138473156207263205803a6457a9a912058⟩, by decide +kernel⟩

private def digitRow131 : CheckedRow 53 :=
  ⟨⟨3,43,0x68a69a0385718311343226910325207425527405a67469184590⟩, by decide +kernel⟩

private def digitRow132 : CheckedRow 53 :=
  ⟨⟨3,44,0xa21a10672773206304925393957044a0367955611518848824a9⟩, by decide +kernel⟩

private def digitRow133 : CheckedRow 53 :=
  ⟨⟨3,45,0x16972102300812609974aa4a8255a29321306513965078834430⟩, by decide +kernel⟩

private def digitRow134 : CheckedRow 53 :=
  ⟨⟨3,46,0x25736349742aa678323904749215093085084160251634198a15⟩, by decide +kernel⟩

private def digitRow135 : CheckedRow 53 :=
  ⟨⟨3,47,0x8079630068348924312721a14aa0135977159528660241469905⟩, by decide +kernel⟩

private def digitRow136 : CheckedRow 53 :=
  ⟨⟨3,48,0x4625007a538476633332a0079204156a912451a121746149a780⟩, by decide +kernel⟩

private def digitRow137 : CheckedRow 53 :=
  ⟨⟨3,51,0x34109176660374478909008875a3873423423a2215215415106⟩, by decide +kernel⟩

private def digitRow138 : CheckedRow 53 :=
  ⟨⟨4,5,0x1a24247155338484a18a0874801523a150675076960290969743⟩, by decide +kernel⟩

private def digitRow139 : CheckedRow 53 :=
  ⟨⟨4,6,0x52a17866524a3a617213491324652319598a84290973330a0004⟩, by decide +kernel⟩

private def digitRow140 : CheckedRow 53 :=
  ⟨⟨4,7,0xaa219271601350103264a05861868907a6379048445982a53536⟩, by decide +kernel⟩

private def digitRow141 : CheckedRow 53 :=
  ⟨⟨4,9,0x38760251a37a78459466072801201564a3490391a13429532789⟩, by decide +kernel⟩

private def digitRow142 : CheckedRow 53 :=
  ⟨⟨4,10,0x39236700146548996628254110010622a365180357487a47395⟩, by decide +kernel⟩

private def digitRow143 : CheckedRow 53 :=
  ⟨⟨4,11,0x310639572606a8605697a85576404508028742411123317521a9⟩, by decide +kernel⟩

private def digitRow144 : CheckedRow 53 :=
  ⟨⟨4,13,0x7a569201527601429596863340351070441147183aa668a73022⟩, by decide +kernel⟩

private def digitRow145 : CheckedRow 53 :=
  ⟨⟨4,14,0x629644a3201889510467015993322231631a720487627954430a⟩, by decide +kernel⟩

private def digitRow146 : CheckedRow 53 :=
  ⟨⟨4,15,0x68a7891839041221aa6750727685230645a0a205466954133813⟩, by decide +kernel⟩

private def digitRow147 : CheckedRow 53 :=
  ⟨⟨4,16,0x266023599913a743851036089828974643aa81560240076a4157⟩, by decide +kernel⟩

private def digitRow148 : CheckedRow 53 :=
  ⟨⟨4,17,0x27317301182a62965803a76055702418459437924108a52a0389⟩, by decide +kernel⟩

private def digitRow149 : CheckedRow 53 :=
  ⟨⟨4,20,0x291161865a7473a62537846450094a533010290a238762209145⟩, by decide +kernel⟩

private def digitRow150 : CheckedRow 53 :=
  ⟨⟨4,21,0x796143585816072a8935a344600a909552412277374a21348090⟩, by decide +kernel⟩

private def digitRow151 : CheckedRow 53 :=
  ⟨⟨4,22,0x7a8071134908a68a82702a214541093569593301562126493754⟩, by decide +kernel⟩

private def digitRow152 : CheckedRow 53 :=
  ⟨⟨4,23,0x208013200a731413a78781626455966475386041a78923955a17⟩, by decide +kernel⟩

private def digitRow153 : CheckedRow 53 :=
  ⟨⟨4,24,0x5426538512764024aa52309982136210614797a106794378853⟩, by decide +kernel⟩

private def digitRow154 : CheckedRow 53 :=
  ⟨⟨4,25,0x94204785451808457630a0180a72193292266362309a61517538⟩, by decide +kernel⟩

private def digitRow155 : CheckedRow 53 :=
  ⟨⟨4,26,0xa435806875370a99a442150941426852587193201026667a3173⟩, by decide +kernel⟩

private def digitRow156 : CheckedRow 53 :=
  ⟨⟨4,28,0x9aa3442863254336141a639252210075a980274915708759186⟩, by decide +kernel⟩

private def digitRow157 : CheckedRow 53 :=
  ⟨⟨4,29,0x9970855a6670a2622538107335839418032941862a741054711a⟩, by decide +kernel⟩

private def digitRow158 : CheckedRow 53 :=
  ⟨⟨4,30,0x1170640107943808248962a3a449172615521333a06875059a32⟩, by decide +kernel⟩

private def digitRow159 : CheckedRow 53 :=
  ⟨⟨4,31,0xa14263a97550755080651933701a62394818a0a6172432926748⟩, by decide +kernel⟩

private def digitRow160 : CheckedRow 53 :=
  ⟨⟨4,32,0x526691764894a3456084a779311407a0352289529053630121a5⟩, by decide +kernel⟩

private def digitRow161 : CheckedRow 53 :=
  ⟨⟨4,33,0x472632327137965a0581914559543968670a280064a1a7603214⟩, by decide +kernel⟩

private def digitRow162 : CheckedRow 53 :=
  ⟨⟨4,34,0x377643123a5a51728258699440a0012a78362980104245106337⟩, by decide +kernel⟩

private def digitRow163 : CheckedRow 53 :=
  ⟨⟨4,35,0x7319598a4708863216025212a879754730504278aa3150163406⟩, by decide +kernel⟩

private def digitRow164 : CheckedRow 53 :=
  ⟨⟨4,36,0x537370a458460390124174236889a845105176696312150225a8⟩, by decide +kernel⟩

private def digitRow165 : CheckedRow 53 :=
  ⟨⟨4,37,0x9054580531736438604349675a1601829571183890249a22217a⟩, by decide +kernel⟩

private def digitRow166 : CheckedRow 53 :=
  ⟨⟨4,38,0x6a0101293453009703218637a7280169a6a785448416152425a9⟩, by decide +kernel⟩

private def digitRow167 : CheckedRow 53 :=
  ⟨⟨4,39,0xa2854a41819a33a035769a142950746180276712720185648503⟩, by decide +kernel⟩

private def digitRow168 : CheckedRow 53 :=
  ⟨⟨4,41,0x9028083273066015240a603164505162867a454a821773273195⟩, by decide +kernel⟩

private def digitRow169 : CheckedRow 53 :=
  ⟨⟨4,42,0x9075373a1a473114704223268813409884209023095652556060⟩, by decide +kernel⟩

private def digitRow170 : CheckedRow 53 :=
  ⟨⟨4,43,0x822715a4493062a160a187a31551990483760732650092083494⟩, by decide +kernel⟩

private def digitRow171 : CheckedRow 53 :=
  ⟨⟨4,44,0x54066250392862a317743160977540104048547169552821aa3a⟩, by decide +kernel⟩

private def digitRow172 : CheckedRow 53 :=
  ⟨⟨4,45,0x6959074566345603431977820322a1310483104426588a216a2⟩, by decide +kernel⟩

private def digitRow173 : CheckedRow 53 :=
  ⟨⟨4,46,0x9a0226038717293333525050494806139176587a2a4184466426⟩, by decide +kernel⟩

private def digitRow174 : CheckedRow 53 :=
  ⟨⟨4,47,0x587236191564409203a1743893a24560148005863a712a621207⟩, by decide +kernel⟩

private def digitRow175 : CheckedRow 53 :=
  ⟨⟨4,50,0x60312517a146480214975175a676034052a2a400263893068549⟩, by decide +kernel⟩

private def digitRow176 : CheckedRow 53 :=
  ⟨⟨4,51,0x1756669a8502705101a25a8a865287241390140a273401042731⟩, by decide +kernel⟩

private def digitRow177 : CheckedRow 53 :=
  ⟨⟨5,6,0x80456a09751a00182705394a3602958242a13638131629774523⟩, by decide +kernel⟩

private def digitRow178 : CheckedRow 53 :=
  ⟨⟨5,7,0x233629a6a06240859938a057140728440831415051496a271523⟩, by decide +kernel⟩

private def digitRow179 : CheckedRow 53 :=
  ⟨⟨5,8,0x313a25945205a234878301a66606091947977a24365198524170⟩, by decide +kernel⟩

private def digitRow180 : CheckedRow 53 :=
  ⟨⟨5,9,0x53816561262187800757613304695603544990279a12a248a4a4⟩, by decide +kernel⟩

private def digitRow181 : CheckedRow 53 :=
  ⟨⟨5,11,0x907046047871926a514926584733a6a3a0798564125053183912⟩, by decide +kernel⟩

private def digitRow182 : CheckedRow 53 :=
  ⟨⟨5,12,0x364251750176838172924829a8529593609703a4674a0205a361⟩, by decide +kernel⟩

private def digitRow183 : CheckedRow 53 :=
  ⟨⟨5,13,0x856a20971537315413210a8a3364a274182a5906026254899748⟩, by decide +kernel⟩

private def digitRow184 : CheckedRow 53 :=
  ⟨⟨5,14,0x5717120706740552095030151a4833a1463688a89952391a2446⟩, by decide +kernel⟩

private def digitRow185 : CheckedRow 53 :=
  ⟨⟨5,16,0x24aa6a53150327060987117a50204365639a7285328638114440⟩, by decide +kernel⟩

private def digitRow186 : CheckedRow 53 :=
  ⟨⟨5,17,0x58a55149702141320636a342237386a79110955567614a80327⟩, by decide +kernel⟩

private def digitRow187 : CheckedRow 53 :=
  ⟨⟨5,19,0x951a3119705a88608522523763a44370876109254a0092634481⟩, by decide +kernel⟩

private def digitRow188 : CheckedRow 53 :=
  ⟨⟨5,21,0x91638150506a262a5906010471573a028a173794723788162473⟩, by decide +kernel⟩

private def digitRow189 : CheckedRow 53 :=
  ⟨⟨5,22,0x46a5261815135a1582a3094806349509418277a928034406a367⟩, by decide +kernel⟩

private def digitRow190 : CheckedRow 53 :=
  ⟨⟨5,23,0x453106101a10569754243097686418289a95542724838a72a301⟩, by decide +kernel⟩

private def digitRow191 : CheckedRow 53 :=
  ⟨⟨5,24,0x720301041a6806335295810371a1a46824759286209206748a59⟩, by decide +kernel⟩

private def digitRow192 : CheckedRow 53 :=
  ⟨⟨5,25,0x1352601a436361205717a953854976020419a308452914578724⟩, by decide +kernel⟩

private def digitRow193 : CheckedRow 53 :=
  ⟨⟨5,26,0x40478219454360286094537a91352831250a162994a57108a367⟩, by decide +kernel⟩

private def digitRow194 : CheckedRow 53 :=
  ⟨⟨5,28,0x27088553a3196423713956099a56623043092a10425847708841⟩, by decide +kernel⟩

private def digitRow195 : CheckedRow 53 :=
  ⟨⟨5,30,0x5144399694982301595662404a35718760427a80735621318aa⟩, by decide +kernel⟩

private def digitRow196 : CheckedRow 53 :=
  ⟨⟨5,31,0xa676317934255405129766641a71019282283298438036a05a00⟩, by decide +kernel⟩

private def digitRow197 : CheckedRow 53 :=
  ⟨⟨5,33,0x44120887523215052a9597041716017339a4286163aa4786358a⟩, by decide +kernel⟩

private def digitRow198 : CheckedRow 53 :=
  ⟨⟨5,34,0x6590351083625594a776457193312624348a0701882a49712306⟩, by decide +kernel⟩

private def digitRow199 : CheckedRow 53 :=
  ⟨⟨5,35,0x52285735300a2234211a64a70829194634356867590400891710⟩, by decide +kernel⟩

private def digitRow200 : CheckedRow 53 :=
  ⟨⟨5,36,0x184711831914579524600583566327a24a384086a217a72620a0⟩, by decide +kernel⟩

private def digitRow201 : CheckedRow 53 :=
  ⟨⟨5,38,0x5694835a6360017846349251a72094251784717563120a208670⟩, by decide +kernel⟩

private def digitRow202 : CheckedRow 53 :=
  ⟨⟨5,39,0x596263a67705884321898090363175154524aa642047311a4892⟩, by decide +kernel⟩

private def digitRow203 : CheckedRow 53 :=
  ⟨⟨5,42,0xa1265a848311224797a8005664073160914a23926874a5a3053⟩, by decide +kernel⟩

private def digitRow204 : CheckedRow 53 :=
  ⟨⟨5,43,0x30317148368540045062a276521285269a318a79138108045279⟩, by decide +kernel⟩

private def digitRow205 : CheckedRow 53 :=
  ⟨⟨5,44,0x8455906311587454379515a1428a6634018223700306297793a2⟩, by decide +kernel⟩

private def digitRow206 : CheckedRow 53 :=
  ⟨⟨5,45,0x886106270855152415127769aa7963354a984043298743103a6⟩, by decide +kernel⟩

private def digitRow207 : CheckedRow 53 :=
  ⟨⟨5,46,0x49136a9825280625114290571710277a6942533a804a06a53803⟩, by decide +kernel⟩

private def digitRow208 : CheckedRow 53 :=
  ⟨⟨5,49,0x6671871725520587a4042594663283030239901978a484256471⟩, by decide +kernel⟩

private def digitRow209 : CheckedRow 53 :=
  ⟨⟨5,50,0x9114839032105446953aa6a604a26a6308172543825017784907⟩, by decide +kernel⟩

private def digitRow210 : CheckedRow 53 :=
  ⟨⟨5,51,0x721190723442898a71083a8534831576a0470565214320669a50⟩, by decide +kernel⟩

private def digitRow211 : CheckedRow 53 :=
  ⟨⟨6,7,0xa8a85092721753691853216a00273179a0532194448647690054⟩, by decide +kernel⟩

private def digitRow212 : CheckedRow 53 :=
  ⟨⟨6,8,0x4390499501a72173387186a966a4a158961020041a8330257452⟩, by decide +kernel⟩

private def digitRow213 : CheckedRow 53 :=
  ⟨⟨6,9,0x7a200865191205202110072884372167a39753856a1383464549⟩, by decide +kernel⟩

private def digitRow214 : CheckedRow 53 :=
  ⟨⟨6,10,0xaa19a0636912643528247548a004099511203275085171743238⟩, by decide +kernel⟩

private def digitRow215 : CheckedRow 53 :=
  ⟨⟨6,11,0x70120026131a617874832353920494609189a55695485021a766⟩, by decide +kernel⟩

private def digitRow216 : CheckedRow 53 :=
  ⟨⟨6,13,0x10158253a479237191299078278038645465148058a330412264⟩, by decide +kernel⟩

private def digitRow217 : CheckedRow 53 :=
  ⟨⟨6,14,0x873a318043a7526a94a017a50467225956698427812330101315⟩, by decide +kernel⟩

private def digitRow218 : CheckedRow 53 :=
  ⟨⟨6,15,0x1419923015673661a542538786008810730a70952926544a22a7⟩, by decide +kernel⟩

private def digitRow219 : CheckedRow 53 :=
  ⟨⟨6,16,0x378804a6975a62545497442601150951936923824071a8203386⟩, by decide +kernel⟩

private def digitRow220 : CheckedRow 53 :=
  ⟨⟨6,17,0x2447265185901a61338a91596736127035a3a5892968744020a⟩, by decide +kernel⟩

private def digitRow221 : CheckedRow 53 :=
  ⟨⟨6,19,0x89265436127a63043a4894571a297510863802539a504167611⟩, by decide +kernel⟩

private def digitRow222 : CheckedRow 53 :=
  ⟨⟨6,20,0x85206009187439518963a651362017722268749a20459173a654⟩, by decide +kernel⟩

private def digitRow223 : CheckedRow 53 :=
  ⟨⟨6,21,0x415861673a3187242154615829329670902138042700039535a4⟩, by decide +kernel⟩

private def digitRow224 : CheckedRow 53 :=
  ⟨⟨6,22,0x71308503235a1a1636a556426097a19429814032527098a4a290⟩, by decide +kernel⟩

private def digitRow225 : CheckedRow 53 :=
  ⟨⟨6,23,0x562618972158587437976330a340a25021606583172261094a4⟩, by decide +kernel⟩

private def digitRow226 : CheckedRow 53 :=
  ⟨⟨6,25,0x3271238953104018a495745990a6072a245a624661a780643311⟩, by decide +kernel⟩

private def digitRow227 : CheckedRow 53 :=
  ⟨⟨6,26,0x919605936211835811637643924a928a242510007a4579a04373⟩, by decide +kernel⟩

private def digitRow228 : CheckedRow 53 :=
  ⟨⟨6,29,0x45319862a695111a07642a70283793904499263040a283503514⟩, by decide +kernel⟩

private def digitRow229 : CheckedRow 53 :=
  ⟨⟨6,31,0x44020034955485071022967168333941a1a6376831295276a951⟩, by decide +kernel⟩

private def digitRow230 : CheckedRow 53 :=
  ⟨⟨6,34,0x3a968962320a182011298453075429a549835735861170041467⟩, by decide +kernel⟩

private def digitRow231 : CheckedRow 53 :=
  ⟨⟨6,35,0x93671443098521a7685a50a87019573869493a54102613a02532⟩, by decide +kernel⟩

private def digitRow232 : CheckedRow 53 :=
  ⟨⟨6,37,0xa672126a96440a549600253135237127613585709a9873147884⟩, by decide +kernel⟩

private def digitRow233 : CheckedRow 53 :=
  ⟨⟨6,38,0x219857200990885a4817523654a3aa7431326708637076149214⟩, by decide +kernel⟩

private def digitRow234 : CheckedRow 53 :=
  ⟨⟨6,39,0xa10a659319229017057059863703453427841028274606113863⟩, by decide +kernel⟩

private def digitRow235 : CheckedRow 53 :=
  ⟨⟨6,41,0x30a6a9739131601275490225574758543068431231048649088a⟩, by decide +kernel⟩

private def digitRow236 : CheckedRow 53 :=
  ⟨⟨6,42,0x83a001511a693743231a76532848573142895974874626010260⟩, by decide +kernel⟩

private def digitRow237 : CheckedRow 53 :=
  ⟨⟨6,43,0x93aa8810a3077264498015503674975286048142163209543251⟩, by decide +kernel⟩

private def digitRow238 : CheckedRow 53 :=
  ⟨⟨6,44,0x526a2429113081063338037150831452a53797401a06942a9760⟩, by decide +kernel⟩

private def digitRow239 : CheckedRow 53 :=
  ⟨⟨6,45,0x2305218427381670005a12aa949233a153613714640460925868⟩, by decide +kernel⟩

private def digitRow240 : CheckedRow 53 :=
  ⟨⟨6,48,0xa610946403454a0996328421253587731882a11a20795701a547⟩, by decide +kernel⟩

private def digitRow241 : CheckedRow 53 :=
  ⟨⟨6,49,0x98a19636045430273a61684028248a391561027a214155523027⟩, by decide +kernel⟩

private def digitRow242 : CheckedRow 53 :=
  ⟨⟨6,50,0x62a3561832218421488800496452770076162a171593369054a0⟩, by decide +kernel⟩

private def digitRow243 : CheckedRow 53 :=
  ⟨⟨6,51,0xa92781754594205627638310a107645230a23801195046378296⟩, by decide +kernel⟩

private def digitRow244 : CheckedRow 53 :=
  ⟨⟨7,8,0x6284a6074a8288aa5481a7023157344753010102359712966359⟩, by decide +kernel⟩

private def digitRow245 : CheckedRow 53 :=
  ⟨⟨7,11,0x55662008a52497a0945306a0a178373825638472491317612917⟩, by decide +kernel⟩

private def digitRow246 : CheckedRow 53 :=
  ⟨⟨7,13,0x31a28a3743890895135645646847002912972325012a677631a5⟩, by decide +kernel⟩

private def digitRow247 : CheckedRow 53 :=
  ⟨⟨7,16,0x527315a3066864366217990800727a0434191175a04383129488⟩, by decide +kernel⟩

private def digitRow248 : CheckedRow 53 :=
  ⟨⟨7,17,0x7757a326028143a20882537930445682a941606103a196852907⟩, by decide +kernel⟩

private def digitRow249 : CheckedRow 53 :=
  ⟨⟨7,19,0x38a2376116488542428020465017539109513762a1a40a725069⟩, by decide +kernel⟩

private def digitRow250 : CheckedRow 53 :=
  ⟨⟨7,22,0x97033210007a625101379641651543a89834194a027253a06493⟩, by decide +kernel⟩

private def digitRow251 : CheckedRow 53 :=
  ⟨⟨7,23,0x170344110121350677898739a25358a759625a20472a48539460⟩, by decide +kernel⟩

private def digitRow252 : CheckedRow 53 :=
  ⟨⟨7,24,0x6757715a715096a06103294a988405a31352043681a2297391a⟩, by decide +kernel⟩

private def digitRow253 : CheckedRow 53 :=
  ⟨⟨7,25,0x26488523284a790275810503a4441377153680a190aa51692631⟩, by decide +kernel⟩

private def digitRow254 : CheckedRow 53 :=
  ⟨⟨7,26,0x6347a2a48539801117a428119095521a53663088637057099642⟩, by decide +kernel⟩

private def digitRow255 : CheckedRow 53 :=
  ⟨⟨7,29,0x82aa1473240088505032254a6517463216497862719873390066⟩, by decide +kernel⟩

private def digitRow256 : CheckedRow 53 :=
  ⟨⟨7,31,0x8451505046a361a32a0971447372021006a73315789846291964⟩, by decide +kernel⟩

private def digitRow257 : CheckedRow 53 :=
  ⟨⟨7,33,0x9613255387497806a31947028a6110576254526238a83a9471⟩, by decide +kernel⟩

private def digitRow258 : CheckedRow 53 :=
  ⟨⟨7,34,0x143845703406895021310575969882a6a16a22370a625a847939⟩, by decide +kernel⟩

private def digitRow259 : CheckedRow 53 :=
  ⟨⟨7,36,0x477910113a24434953236813825505117a252046075aa996a98⟩, by decide +kernel⟩

private def digitRow260 : CheckedRow 53 :=
  ⟨⟨7,37,0x400303069a6475a198395a4106723769310472284a52a1224818⟩, by decide +kernel⟩

private def digitRow261 : CheckedRow 53 :=
  ⟨⟨7,38,0x32741510022154aa98574319298688983016a73a57640a082636⟩, by decide +kernel⟩

private def digitRow262 : CheckedRow 53 :=
  ⟨⟨7,39,0x4364387129273573586a3816100a9a6842122721540a38795003⟩, by decide +kernel⟩

private def digitRow263 : CheckedRow 53 :=
  ⟨⟨7,41,0x276157a131538002a43828488795710350441650a02979366361⟩, by decide +kernel⟩

private def digitRow264 : CheckedRow 53 :=
  ⟨⟨7,43,0x904528042129a5015a6741478765337a806243512a3210829935⟩, by decide +kernel⟩

private def digitRow265 : CheckedRow 53 :=
  ⟨⟨7,44,0x513677a735263160250284020644002a4199357184816a9a9534⟩, by decide +kernel⟩

private def digitRow266 : CheckedRow 53 :=
  ⟨⟨7,47,0x922a412454902231756485303057a50161790873682a9a653143⟩, by decide +kernel⟩

private def digitRow267 : CheckedRow 53 :=
  ⟨⟨7,48,0x2a24940343880a82300863531481a01795646267227471052739⟩, by decide +kernel⟩

private def digitRow268 : CheckedRow 53 :=
  ⟨⟨7,50,0x29049a398350987744171536829645830122373023785a460271⟩, by decide +kernel⟩

private def digitRow269 : CheckedRow 53 :=
  ⟨⟨7,51,0x4837143530273410741304604226a06669a2809591151558027a⟩, by decide +kernel⟩

private def digitRow270 : CheckedRow 53 :=
  ⟨⟨8,10,0x424a160137363566003a572530485481169a048a926198717742⟩, by decide +kernel⟩

private def digitRow271 : CheckedRow 53 :=
  ⟨⟨8,11,0xa523509803814601170377899801813243a6225144149a29566a⟩, by decide +kernel⟩

private def digitRow272 : CheckedRow 53 :=
  ⟨⟨8,12,0x6218065344a26139a197293037114152a5338a75228404690670⟩, by decide +kernel⟩

private def digitRow273 : CheckedRow 53 :=
  ⟨⟨8,13,0x64010973850128973209679684136a8952111382a44755a4203a⟩, by decide +kernel⟩

private def digitRow274 : CheckedRow 53 :=
  ⟨⟨8,14,0x92039438966110a727a4585160864a5011a65709423882212537⟩, by decide +kernel⟩

private def digitRow275 : CheckedRow 53 :=
  ⟨⟨8,15,0x64284815016aa15574059833429a07255796139403179a362002⟩, by decide +kernel⟩

private def digitRow276 : CheckedRow 53 :=
  ⟨⟨8,17,0xaa789a832a646017232633532047589514517a80692950163010⟩, by decide +kernel⟩

private def digitRow277 : CheckedRow 53 :=
  ⟨⟨8,21,0x18a8028a1425324086133328724a9355591447679009056961a7⟩, by decide +kernel⟩

private def digitRow278 : CheckedRow 53 :=
  ⟨⟨8,22,0x125340960a798217a432646785a0625944308121375937a86641⟩, by decide +kernel⟩

private def digitRow279 : CheckedRow 53 :=
  ⟨⟨8,23,0x253538690825a4454957743a4157210133a01927860012680916⟩, by decide +kernel⟩

private def digitRow280 : CheckedRow 53 :=
  ⟨⟨8,25,0x29a76015159176a124813a96402389424235786087a510a39293⟩, by decide +kernel⟩

private def digitRow281 : CheckedRow 53 :=
  ⟨⟨8,26,0x968702346a4310819515132096546233054053788242015aa770⟩, by decide +kernel⟩

private def digitRow282 : CheckedRow 53 :=
  ⟨⟨8,28,0x704131722647146138200a95021683059552905796041a36a398⟩, by decide +kernel⟩

private def digitRow283 : CheckedRow 53 :=
  ⟨⟨8,29,0x310984295a21304a68433656947244530920077aa86115826721⟩, by decide +kernel⟩

private def digitRow284 : CheckedRow 53 :=
  ⟨⟨8,30,0x309026129235a64a26749350110672154575aa88084141702838⟩, by decide +kernel⟩

private def digitRow285 : CheckedRow 53 :=
  ⟨⟨8,31,0x783676203855644446318103aa41791662072174a25995205823⟩, by decide +kernel⟩

private def digitRow286 : CheckedRow 53 :=
  ⟨⟨8,33,0x1042940255892a54a633771a8392617602309728758a70134104⟩, by decide +kernel⟩

private def digitRow287 : CheckedRow 53 :=
  ⟨⟨8,34,0x80371891a67469644224a9710121854a700138a365993233525⟩, by decide +kernel⟩

private def digitRow288 : CheckedRow 53 :=
  ⟨⟨8,35,0x13623019506a205357a7578336479480529192110498243460a2⟩, by decide +kernel⟩

private def digitRow289 : CheckedRow 53 :=
  ⟨⟨8,36,0x6865611219a357a4478273a78650098536241504408a99252039⟩, by decide +kernel⟩

private def digitRow290 : CheckedRow 53 :=
  ⟨⟨8,37,0x986313107411474a35a665837520281076242689594309013451⟩, by decide +kernel⟩

private def digitRow291 : CheckedRow 53 :=
  ⟨⟨8,41,0x347526122270086984a40a305a95a2a34681091a913541081537⟩, by decide +kernel⟩

private def digitRow292 : CheckedRow 53 :=
  ⟨⟨8,42,0x690516673116213a629440027327231951048a9635a776805a49⟩, by decide +kernel⟩

private def digitRow293 : CheckedRow 53 :=
  ⟨⟨8,43,0x73310785424572160a152251442a877933609a8a6a1084506396⟩, by decide +kernel⟩

private def digitRow294 : CheckedRow 53 :=
  ⟨⟨8,46,0x1a25a3611a309511188440768823542775199070674223450862⟩, by decide +kernel⟩

private def digitRow295 : CheckedRow 53 :=
  ⟨⟨8,47,0x267345220705791068a52757486a49a136210591833154a80398⟩, by decide +kernel⟩

private def digitRow296 : CheckedRow 53 :=
  ⟨⟨8,49,0x373158593120202701a8595593426194872664697a07a0340184⟩, by decide +kernel⟩

private def digitRow297 : CheckedRow 53 :=
  ⟨⟨8,50,0x3242982356a175a054537160419101624206581034a8657a0938⟩, by decide +kernel⟩

private def digitRow298 : CheckedRow 53 :=
  ⟨⟨8,51,0x235697416356117a52901772821a8604024843a41976a0055903⟩, by decide +kernel⟩

private def digitRow299 : CheckedRow 53 :=
  ⟨⟨10,11,0x3543770529490877a0924509162048a743819651285145638216⟩, by decide +kernel⟩

private def digitRow300 : CheckedRow 53 :=
  ⟨⟨10,12,0x6411526833738a15286a93902a8723191964452745100074015a⟩, by decide +kernel⟩

private def digitRow301 : CheckedRow 53 :=
  ⟨⟨10,13,0x19024286513533288600423a7541491100793092710666aa7524⟩, by decide +kernel⟩

private def digitRow302 : CheckedRow 53 :=
  ⟨⟨10,14,0x60139150547170a459276301584a35816226410722762a993a33⟩, by decide +kernel⟩

private def digitRow303 : CheckedRow 53 :=
  ⟨⟨10,15,0x1509879483402a545137221380403a9601a2287466a596701859⟩, by decide +kernel⟩

private def digitRow304 : CheckedRow 53 :=
  ⟨⟨10,16,0x409385119289a4208726357a0717447a230693a0625173481256⟩, by decide +kernel⟩

private def digitRow305 : CheckedRow 53 :=
  ⟨⟨10,19,0x23a61804844254108239827a56916409799716302045136a8587⟩, by decide +kernel⟩

private def digitRow306 : CheckedRow 53 :=
  ⟨⟨10,22,0x8a9870334a81a035914811208093491340751622720572635624⟩, by decide +kernel⟩

private def digitRow307 : CheckedRow 53 :=
  ⟨⟨10,23,0x27833831703019469a247360250681437549125478a2996a139⟩, by decide +kernel⟩

private def digitRow308 : CheckedRow 53 :=
  ⟨⟨10,24,0x555933723a84049a2631a07208216744a6851628077531400961⟩, by decide +kernel⟩

private def digitRow309 : CheckedRow 53 :=
  ⟨⟨10,25,0x35a170943a03aa44190188289046323311970722858667563925⟩, by decide +kernel⟩

private def digitRow310 : CheckedRow 53 :=
  ⟨⟨10,26,0x379828a283191729a646a53750224030a6571044871205309154⟩, by decide +kernel⟩

private def digitRow311 : CheckedRow 53 :=
  ⟨⟨10,28,0x74072a5113976309036391a728258946510a025691a483384274⟩, by decide +kernel⟩

private def digitRow312 : CheckedRow 53 :=
  ⟨⟨10,31,0x67a048a1033168949376455a87498245217032521330a6250116⟩, by decide +kernel⟩

private def digitRow313 : CheckedRow 53 :=
  ⟨⟨10,33,0x766849142029786353128a73275a0280166174551a9093547a8⟩, by decide +kernel⟩

private def digitRow314 : CheckedRow 53 :=
  ⟨⟨10,34,0x56526281064a3811722417430469a455922a3805718135032937⟩, by decide +kernel⟩

private def digitRow315 : CheckedRow 53 :=
  ⟨⟨10,35,0xa7254962143213770989137632640145525128a08a53709860⟩, by decide +kernel⟩

private def digitRow316 : CheckedRow 53 :=
  ⟨⟨10,36,0x67aa7934432851050a8639539856709342240806235462111218⟩, by decide +kernel⟩

private def digitRow317 : CheckedRow 53 :=
  ⟨⟨10,39,0x77495390157a4a22838641216310902746081286632a09834550⟩, by decide +kernel⟩

private def digitRow318 : CheckedRow 53 :=
  ⟨⟨10,44,0x38143098a194625236a957083a382413049a6432660756251710⟩, by decide +kernel⟩

private def digitRow319 : CheckedRow 53 :=
  ⟨⟨10,45,0x33a9770002748021869562704435a214a83673191562432510a9⟩, by decide +kernel⟩

private def digitRow320 : CheckedRow 53 :=
  ⟨⟨10,46,0x90a768456081924747a36713244302869032752a530181a36145⟩, by decide +kernel⟩

private def digitRow321 : CheckedRow 53 :=
  ⟨⟨10,48,0x7012942603898aa95a916125776253413344160011aa73595802⟩, by decide +kernel⟩

private def digitRow322 : CheckedRow 53 :=
  ⟨⟨10,49,0x287813924453787362761a542495a1042906a887a36139060485⟩, by decide +kernel⟩

private def digitRow323 : CheckedRow 53 :=
  ⟨⟨10,51,0x290835246869239852454577200141a410a315897160764830a3⟩, by decide +kernel⟩

private def digitRow324 : CheckedRow 53 :=
  ⟨⟨11,12,0x4a62303153a6068735a125a2940201894815167579a844620309⟩, by decide +kernel⟩

private def digitRow325 : CheckedRow 53 :=
  ⟨⟨11,14,0x6896576423251699531272101981aa720464358434301a207700⟩, by decide +kernel⟩

private def digitRow326 : CheckedRow 53 :=
  ⟨⟨11,15,0xa8a27567725975013175960326360a0a9445a194361801205818⟩, by decide +kernel⟩

private def digitRow327 : CheckedRow 53 :=
  ⟨⟨11,19,0x7368304aa105812910112395a70244326446176259a5a38749⟩, by decide +kernel⟩

private def digitRow328 : CheckedRow 53 :=
  ⟨⟨11,21,0x6482779041012864564328a9057a609384a01519aa6103925231⟩, by decide +kernel⟩

private def digitRow329 : CheckedRow 53 :=
  ⟨⟨11,23,0x2514310955847030aa8491571766302943136085a62296467289⟩, by decide +kernel⟩

private def digitRow330 : CheckedRow 53 :=
  ⟨⟨11,25,0x1412412074aaa7694960274a3006613588971630581227193a35⟩, by decide +kernel⟩

private def digitRow331 : CheckedRow 53 :=
  ⟨⟨11,26,0x93865a347231a496a5001040810101a5324262a7481598347625⟩, by decide +kernel⟩

private def digitRow332 : CheckedRow 53 :=
  ⟨⟨11,28,0x1a8a927387150049223571807342113672259913860a6434540a⟩, by decide +kernel⟩

private def digitRow333 : CheckedRow 53 :=
  ⟨⟨11,30,0x2175a8036535186910205863583213406475248127493aa70827⟩, by decide +kernel⟩

private def digitRow334 : CheckedRow 53 :=
  ⟨⟨11,31,0x2908a3122156a77398874023409632815a470756a51264403112⟩, by decide +kernel⟩

private def digitRow335 : CheckedRow 53 :=
  ⟨⟨11,36,0x46481a21131942933509307527a4697931556042006087a88a22⟩, by decide +kernel⟩

private def digitRow336 : CheckedRow 53 :=
  ⟨⟨11,37,0x816096905274121541528287067a634351813a79024a793806aa⟩, by decide +kernel⟩

private def digitRow337 : CheckedRow 53 :=
  ⟨⟨11,43,0x83a004885237a1407550a42198205614370a26339211a5619474⟩, by decide +kernel⟩

private def digitRow338 : CheckedRow 53 :=
  ⟨⟨11,45,0x723405137121846570468064912a83422a015136597982a02436⟩, by decide +kernel⟩

private def digitRow339 : CheckedRow 53 :=
  ⟨⟨11,48,0x8096498a9523225600144867a159138261a85304a07154363723⟩, by decide +kernel⟩

private def digitRow340 : CheckedRow 53 :=
  ⟨⟨11,49,0x1629793798107a11418048253a8342a680536245630147824a5⟩, by decide +kernel⟩

private def digitRow341 : CheckedRow 53 :=
  ⟨⟨11,50,0x832779148243555911058476640440a602019231a68a732759a1⟩, by decide +kernel⟩

private def digitRow342 : CheckedRow 53 :=
  ⟨⟨11,51,0x20769326494a83021631635999740117a645a2a54880781a527⟩, by decide +kernel⟩

private def digitRow343 : CheckedRow 53 :=
  ⟨⟨12,15,0x2769048014663a95337823a657a901481522290116845a01849⟩, by decide +kernel⟩

private def digitRow344 : CheckedRow 53 :=
  ⟨⟨12,17,0x4314019260a33710958652111049274a36a76922658945773058⟩, by decide +kernel⟩

private def digitRow345 : CheckedRow 53 :=
  ⟨⟨12,21,0x7a22a6185153125009143410274597097339aa37656473004682⟩, by decide +kernel⟩

private def digitRow346 : CheckedRow 53 :=
  ⟨⟨12,22,0x369a804851016a5636470a318251a4523524040327910677a894⟩, by decide +kernel⟩

private def digitRow347 : CheckedRow 53 :=
  ⟨⟨12,23,0x61040534588640372100608178013962613252a5954294842377⟩, by decide +kernel⟩

private def digitRow348 : CheckedRow 53 :=
  ⟨⟨12,25,0x448a2029901127486aa915417933106523203518684074667745⟩, by decide +kernel⟩

private def digitRow349 : CheckedRow 53 :=
  ⟨⟨12,34,0x543200852103467272085368985112a123914679a4a7412a3560⟩, by decide +kernel⟩

private def digitRow350 : CheckedRow 53 :=
  ⟨⟨12,35,0x9a26114105055275378a009a9714280a53336848467306926421⟩, by decide +kernel⟩

private def digitRow351 : CheckedRow 53 :=
  ⟨⟨12,37,0x24159068134630197a9051274228091a0a6a4846732833a56587⟩, by decide +kernel⟩

private def digitRow352 : CheckedRow 53 :=
  ⟨⟨12,39,0x10012458a33047466565a26937981812753139274995208a3064⟩, by decide +kernel⟩

private def digitRow353 : CheckedRow 53 :=
  ⟨⟨12,42,0xa07a2564934137748a03259879811301662285420895534061a7⟩, by decide +kernel⟩

private def digitRow354 : CheckedRow 53 :=
  ⟨⟨12,44,0x95751112aa708299aa4643715560083658283727635420903401⟩, by decide +kernel⟩

private def digitRow355 : CheckedRow 53 :=
  ⟨⟨12,45,0x7112291654891242758858931834036a07400354a63861a6724⟩, by decide +kernel⟩

private def digitRow356 : CheckedRow 53 :=
  ⟨⟨12,46,0x425a9263274a48246781009725017951073923861615005a84a3⟩, by decide +kernel⟩

private def digitRow357 : CheckedRow 53 :=
  ⟨⟨12,47,0x9a3657815008156a089641aa29274375028531a9636079402342⟩, by decide +kernel⟩

private def digitRow358 : CheckedRow 53 :=
  ⟨⟨12,49,0x6004a485915886721121708046209868216359024a54a7303579⟩, by decide +kernel⟩

private def digitRow359 : CheckedRow 53 :=
  ⟨⟨12,50,0x8967a60246283360a43627592a51848051358714514099013712⟩, by decide +kernel⟩

private def digitRow360 : CheckedRow 53 :=
  ⟨⟨12,51,0x71446801222a386433210850559a2961006799473a57a1a60289⟩, by decide +kernel⟩

private def digitRow361 : CheckedRow 53 :=
  ⟨⟨13,14,0x374526605a82925420387124510167a5729036a430391418820a⟩, by decide +kernel⟩

private def digitRow362 : CheckedRow 53 :=
  ⟨⟨13,15,0x44072553a0273230aa71288669a1851462097666910113533840⟩, by decide +kernel⟩

private def digitRow363 : CheckedRow 53 :=
  ⟨⟨13,19,0x7a142461098048051230a501014732802a653228a67951437905⟩, by decide +kernel⟩

private def digitRow364 : CheckedRow 53 :=
  ⟨⟨13,21,0x252a1887a325171942555409a04304663173a06048a528609767⟩, by decide +kernel⟩

private def digitRow365 : CheckedRow 53 :=
  ⟨⟨13,23,0x70a069350a09161802454627674a930125383011926235785427⟩, by decide +kernel⟩

private def digitRow366 : CheckedRow 53 :=
  ⟨⟨13,28,0x302978974708a588485833624a6a147929155346610121002307⟩, by decide +kernel⟩

private def digitRow367 : CheckedRow 53 :=
  ⟨⟨13,30,0x45074381662983150a3370027876824a517094401213391a7825⟩, by decide +kernel⟩

private def digitRow368 : CheckedRow 53 :=
  ⟨⟨13,34,0x146a7458385a120457448931613a695267025026083127794390⟩, by decide +kernel⟩

private def digitRow369 : CheckedRow 53 :=
  ⟨⟨13,35,0xa974544635117a88159301584326192457a44820a63027006372⟩, by decide +kernel⟩

private def digitRow370 : CheckedRow 53 :=
  ⟨⟨13,36,0x754906938a3a28a4603a50258611342102528179a07137065684⟩, by decide +kernel⟩

private def digitRow371 : CheckedRow 53 :=
  ⟨⟨13,41,0x12a00755588814136163837342605120a52346124a9aa7949900⟩, by decide +kernel⟩

private def digitRow372 : CheckedRow 53 :=
  ⟨⟨13,42,0x193545670425640a16285757732889139a891002683a214a6a40⟩, by decide +kernel⟩

private def digitRow373 : CheckedRow 53 :=
  ⟨⟨13,44,0x8564169393a771827304022a303246609747118a201980155a53⟩, by decide +kernel⟩

private def digitRow374 : CheckedRow 53 :=
  ⟨⟨13,46,0x941853863165620721205317046a41a4330608737717a5599982⟩, by decide +kernel⟩

private def digitRow375 : CheckedRow 53 :=
  ⟨⟨13,47,0xa42402310091847a418932aa271645050a036539725161639654⟩, by decide +kernel⟩

private def digitRow376 : CheckedRow 53 :=
  ⟨⟨14,19,0x65216837779a30132a139146308420885442092a007573145519⟩, by decide +kernel⟩

private def digitRow377 : CheckedRow 53 :=
  ⟨⟨14,21,0x49329a04535a145776517893a569a07066134202332781384a00⟩, by decide +kernel⟩

private def digitRow378 : CheckedRow 53 :=
  ⟨⟨14,22,0xaa6901217385451a31920578105593386024409438706924a571⟩, by decide +kernel⟩

private def digitRow379 : CheckedRow 53 :=
  ⟨⟨14,25,0x345773646030346714693611779a8125a828a500410552922092⟩, by decide +kernel⟩

private def digitRow380 : CheckedRow 53 :=
  ⟨⟨14,26,0x789821891062440aa53642258213a593601407a4975367163a7⟩, by decide +kernel⟩

private def digitRow381 : CheckedRow 53 :=
  ⟨⟨14,33,0x9985831944851254a53a70216621633a57a6741861002237007⟩, by decide +kernel⟩

private def digitRow382 : CheckedRow 53 :=
  ⟨⟨14,36,0x25120a1364742367507892a40952aa4878490579563136918a7⟩, by decide +kernel⟩

private def digitRow383 : CheckedRow 53 :=
  ⟨⟨14,41,0x860817363599784319912a6aa25316282607054721a743a65004⟩, by decide +kernel⟩

private def digitRow384 : CheckedRow 53 :=
  ⟨⟨14,43,0x7736a48156160928aa503974242902163586370447a1530915a1⟩, by decide +kernel⟩

private def digitRow385 : CheckedRow 53 :=
  ⟨⟨14,44,0x86a211494622a35713089348785295a89135044763010760547a⟩, by decide +kernel⟩

private def digitRow386 : CheckedRow 53 :=
  ⟨⟨14,46,0x826105907a1a973612913858920394575726734440041a8386a6⟩, by decide +kernel⟩

private def digitRow387 : CheckedRow 53 :=
  ⟨⟨14,47,0x35751419962493165004a86687216683425239a85409a10713a7⟩, by decide +kernel⟩

private def digitRow388 : CheckedRow 53 :=
  ⟨⟨14,51,0x3925a30547169a5109246428521687043033a61930581a81474⟩, by decide +kernel⟩

private def digitRow389 : CheckedRow 53 :=
  ⟨⟨15,23,0x1289976418495147770764502503620a623619841188a236305⟩, by decide +kernel⟩

private def digitRow390 : CheckedRow 53 :=
  ⟨⟨15,24,0x1a4a410932652597513647a7a63138378956826992a03510404⟩, by decide +kernel⟩

private def digitRow391 : CheckedRow 53 :=
  ⟨⟨15,25,0x11298687375063531430959917128664725240063471840aa65a⟩, by decide +kernel⟩

private def digitRow392 : CheckedRow 53 :=
  ⟨⟨15,26,0x89a59016018a73292a46602105a883333467202937154816a604⟩, by decide +kernel⟩

private def digitRow393 : CheckedRow 53 :=
  ⟨⟨15,33,0x261a623462a12988381191103a087645764705a2705240995315⟩, by decide +kernel⟩

private def digitRow394 : CheckedRow 53 :=
  ⟨⟨15,39,0x23562a34070856411963131404957a69186320a7415280788279⟩, by decide +kernel⟩

private def digitRow395 : CheckedRow 53 :=
  ⟨⟨15,42,0x781079958223300a56a260775416164685335125240872314196⟩, by decide +kernel⟩

private def digitRow396 : CheckedRow 53 :=
  ⟨⟨15,43,0x3298654072243790a1104486375243a99105853157062618aa51⟩, by decide +kernel⟩

private def digitRow397 : CheckedRow 53 :=
  ⟨⟨15,47,0xa020217959655a8037426611201a537813374641899362844500⟩, by decide +kernel⟩

private def digitRow398 : CheckedRow 53 :=
  ⟨⟨15,48,0x91522760a06a024946052343178a5193a00484151682199587a3⟩, by decide +kernel⟩

private def digitRow399 : CheckedRow 53 :=
  ⟨⟨15,50,0x1960602398760a422a9779304112221a53183640549534017758⟩, by decide +kernel⟩

private def digitRow400 : CheckedRow 53 :=
  ⟨⟨17,21,0x17a7754a1a97526465833a983272840304526300912133891785⟩, by decide +kernel⟩

private def digitRow401 : CheckedRow 53 :=
  ⟨⟨17,23,0x168244a4988540353332723015a6a03a1807501721929930a436⟩, by decide +kernel⟩

private def digitRow402 : CheckedRow 53 :=
  ⟨⟨17,24,0x8653a2131904048048a4075837360a994204a727715a12506236⟩, by decide +kernel⟩

private def digitRow403 : CheckedRow 53 :=
  ⟨⟨17,33,0x932019808297670a9524552665182032177054a68aa044431135⟩, by decide +kernel⟩

private def digitRow404 : CheckedRow 53 :=
  ⟨⟨17,37,0x7143913605180000749223270786971a66854211439a54821542⟩, by decide +kernel⟩

private def digitRow405 : CheckedRow 53 :=
  ⟨⟨17,39,0x80753805763204869119128a719340133075722a39a86459414a⟩, by decide +kernel⟩

private def digitRow406 : CheckedRow 53 :=
  ⟨⟨17,42,0x217159096448a98151343300a94272a5894017603636a502217⟩, by decide +kernel⟩

private def digitRow407 : CheckedRow 53 :=
  ⟨⟨17,48,0x35834853917796095028225511a66a2442a4a032901706193844⟩, by decide +kernel⟩

private def digitRow408 : CheckedRow 53 :=
  ⟨⟨21,23,0x1608490428a12170a97a2243337671923450032a10657398155⟩, by decide +kernel⟩

private def digitRow409 : CheckedRow 53 :=
  ⟨⟨21,24,0x21362731613780438259764415024875493605085aa30a62811⟩, by decide +kernel⟩

private def digitRow410 : CheckedRow 53 :=
  ⟨⟨21,33,0x45857623a8639203510617416614a2339a42748605a824187110⟩, by decide +kernel⟩

private def digitRow411 : CheckedRow 53 :=
  ⟨⟨21,34,0x23877410081406aa503278320a46867175967295195933702a61⟩, by decide +kernel⟩

private def digitRow412 : CheckedRow 53 :=
  ⟨⟨21,35,0x49210839630205424a82751695591421775837a87156a30069a4⟩, by decide +kernel⟩

private def digitRow413 : CheckedRow 53 :=
  ⟨⟨21,43,0x8611223065a29a305127a7470641a38980557403445410172639⟩, by decide +kernel⟩

private def digitRow414 : CheckedRow 53 :=
  ⟨⟨21,44,0x52a82131a76840153842708956204a5957720218611367690334⟩, by decide +kernel⟩

private def digitRow415 : CheckedRow 53 :=
  ⟨⟨21,47,0x15610272933494a517a01508440a4523451307a628071a468232⟩, by decide +kernel⟩

private def digitRow416 : CheckedRow 53 :=
  ⟨⟨22,23,0x124911785420a2605843a33069a469921330275551167a04898a⟩, by decide +kernel⟩

private def digitRow417 : CheckedRow 53 :=
  ⟨⟨22,24,0x8175792957148306a90563a4386750058a469984271022216331⟩, by decide +kernel⟩

private def digitRow418 : CheckedRow 53 :=
  ⟨⟨22,28,0x85053923157206a631a44502256092489a811719439013780746⟩, by decide +kernel⟩

private def digitRow419 : CheckedRow 53 :=
  ⟨⟨22,33,0x1596650027835141729698210a272847371535a06a984a134040⟩, by decide +kernel⟩

private def digitRow420 : CheckedRow 53 :=
  ⟨⟨22,36,0x6057a1602a1483257037582308851614817a6291425039439476⟩, by decide +kernel⟩

private def digitRow421 : CheckedRow 53 :=
  ⟨⟨22,37,0x26546a0a19752410508753279373a86a384952380a1902011466⟩, by decide +kernel⟩

private def digitRow422 : CheckedRow 53 :=
  ⟨⟨22,42,0x76943a10a2652994a33151209810485a13654827026076434075⟩, by decide +kernel⟩

private def digitRow423 : CheckedRow 53 :=
  ⟨⟨22,45,0x5265268442a73800247791756312540a39796301882615a01419⟩, by decide +kernel⟩

private def digitRow424 : CheckedRow 53 :=
  ⟨⟨22,50,0x5a63901611a252636257282078208a839044841a4075359134a7⟩, by decide +kernel⟩

private def digitRow425 : CheckedRow 53 :=
  ⟨⟨22,51,0x60a35441760095a53290529271a815112264a439309870783607⟩, by decide +kernel⟩

private def digitRow426 : CheckedRow 53 :=
  ⟨⟨23,28,0x219a1185a9041602150a483544386403377717862862a2093845⟩, by decide +kernel⟩

private def digitRow427 : CheckedRow 53 :=
  ⟨⟨23,33,0x873208157310540539360974159a8076a673221a64356851a342⟩, by decide +kernel⟩

private def digitRow428 : CheckedRow 53 :=
  ⟨⟨23,35,0x61702805306985625452177a398022441613a01874287a319340⟩, by decide +kernel⟩

private def digitRow429 : CheckedRow 53 :=
  ⟨⟨23,37,0x320615178536a1662484a38934a257501253a98374487104021⟩, by decide +kernel⟩

private def digitRow430 : CheckedRow 53 :=
  ⟨⟨24,34,0x3a05418938762281799a1074702852469440a53811240a665332⟩, by decide +kernel⟩

private def digitRow431 : CheckedRow 53 :=
  ⟨⟨24,35,0x8052652283a611417055093949786502293a714668037a4434a1⟩, by decide +kernel⟩

private def digitRow432 : CheckedRow 53 :=
  ⟨⟨24,36,0xa293085640600744613516199528038123a7413377a48224575a⟩, by decide +kernel⟩

private def digitRow433 : CheckedRow 53 :=
  ⟨⟨24,45,0x91048325a775626970708879190326652a334a34814756051134⟩, by decide +kernel⟩

private def digitRow434 : CheckedRow 53 :=
  ⟨⟨24,50,0x566274312408219736a411540237a2613883578519900795a847⟩, by decide +kernel⟩

private def digitRow435 : CheckedRow 53 :=
  ⟨⟨26,28,0x194328573839a68a54092073782116247a685645019928541075⟩, by decide +kernel⟩

private def digitRow436 : CheckedRow 53 :=
  ⟨⟨26,35,0xa507a628353a1329281418a3591756812040000532674457946a⟩, by decide +kernel⟩

private def digitRow437 : CheckedRow 53 :=
  ⟨⟨26,36,0xa326190417452519038043580499a733a812047275267306176a⟩, by decide +kernel⟩

private def digitRow438 : CheckedRow 53 :=
  ⟨⟨26,39,0x938617659860044a05513334818a78a246520907247a12712135⟩, by decide +kernel⟩

private def digitRow439 : CheckedRow 53 :=
  ⟨⟨28,44,0x96748306a82a8354114701327705015971664a28050645824312⟩, by decide +kernel⟩

private def digitRow440 : CheckedRow 53 :=
  ⟨⟨34,39,0x6803780634116171aa22447246535646081395282049259913a⟩, by decide +kernel⟩

private def digitRow441 : CheckedRow 53 :=
  ⟨⟨37,43,0x7046a063a82317a519851222649075a96384013385947170a526⟩, by decide +kernel⟩

private def rows : Array (CheckedRow 53) := #[
  digitRow0, digitRow1, digitRow2, digitRow3, digitRow4, digitRow5, digitRow6, digitRow7,
  digitRow8, digitRow9, digitRow10, digitRow11, digitRow12, digitRow13, digitRow14, digitRow15,
  digitRow16, digitRow17, digitRow18, digitRow19, digitRow20, digitRow21, digitRow22, digitRow23,
  digitRow24, digitRow25, digitRow26, digitRow27, digitRow28, digitRow29, digitRow30, digitRow31,
  digitRow32, digitRow33, digitRow34, digitRow35, digitRow36, digitRow37, digitRow38, digitRow39,
  digitRow40, digitRow41, digitRow42, digitRow43, digitRow44, digitRow45, digitRow46, digitRow47,
  digitRow48, digitRow49, digitRow50, digitRow51, digitRow52, digitRow53, digitRow54, digitRow55,
  digitRow56, digitRow57, digitRow58, digitRow59, digitRow60, digitRow61, digitRow62, digitRow63,
  digitRow64, digitRow65, digitRow66, digitRow67, digitRow68, digitRow69, digitRow70, digitRow71,
  digitRow72, digitRow73, digitRow74, digitRow75, digitRow76, digitRow77, digitRow78, digitRow79,
  digitRow80, digitRow81, digitRow82, digitRow83, digitRow84, digitRow85, digitRow86, digitRow87,
  digitRow88, digitRow89, digitRow90, digitRow91, digitRow92, digitRow93, digitRow94, digitRow95,
  digitRow96, digitRow97, digitRow98, digitRow99, digitRow100, digitRow101, digitRow102, digitRow103,
  digitRow104, digitRow105, digitRow106, digitRow107, digitRow108, digitRow109, digitRow110, digitRow111,
  digitRow112, digitRow113, digitRow114, digitRow115, digitRow116, digitRow117, digitRow118, digitRow119,
  digitRow120, digitRow121, digitRow122, digitRow123, digitRow124, digitRow125, digitRow126, digitRow127,
  digitRow128, digitRow129, digitRow130, digitRow131, digitRow132, digitRow133, digitRow134, digitRow135,
  digitRow136, digitRow137, digitRow138, digitRow139, digitRow140, digitRow141, digitRow142, digitRow143,
  digitRow144, digitRow145, digitRow146, digitRow147, digitRow148, digitRow149, digitRow150, digitRow151,
  digitRow152, digitRow153, digitRow154, digitRow155, digitRow156, digitRow157, digitRow158, digitRow159,
  digitRow160, digitRow161, digitRow162, digitRow163, digitRow164, digitRow165, digitRow166, digitRow167,
  digitRow168, digitRow169, digitRow170, digitRow171, digitRow172, digitRow173, digitRow174, digitRow175,
  digitRow176, digitRow177, digitRow178, digitRow179, digitRow180, digitRow181, digitRow182, digitRow183,
  digitRow184, digitRow185, digitRow186, digitRow187, digitRow188, digitRow189, digitRow190, digitRow191,
  digitRow192, digitRow193, digitRow194, digitRow195, digitRow196, digitRow197, digitRow198, digitRow199,
  digitRow200, digitRow201, digitRow202, digitRow203, digitRow204, digitRow205, digitRow206, digitRow207,
  digitRow208, digitRow209, digitRow210, digitRow211, digitRow212, digitRow213, digitRow214, digitRow215,
  digitRow216, digitRow217, digitRow218, digitRow219, digitRow220, digitRow221, digitRow222, digitRow223,
  digitRow224, digitRow225, digitRow226, digitRow227, digitRow228, digitRow229, digitRow230, digitRow231,
  digitRow232, digitRow233, digitRow234, digitRow235, digitRow236, digitRow237, digitRow238, digitRow239,
  digitRow240, digitRow241, digitRow242, digitRow243, digitRow244, digitRow245, digitRow246, digitRow247,
  digitRow248, digitRow249, digitRow250, digitRow251, digitRow252, digitRow253, digitRow254, digitRow255,
  digitRow256, digitRow257, digitRow258, digitRow259, digitRow260, digitRow261, digitRow262, digitRow263,
  digitRow264, digitRow265, digitRow266, digitRow267, digitRow268, digitRow269, digitRow270, digitRow271,
  digitRow272, digitRow273, digitRow274, digitRow275, digitRow276, digitRow277, digitRow278, digitRow279,
  digitRow280, digitRow281, digitRow282, digitRow283, digitRow284, digitRow285, digitRow286, digitRow287,
  digitRow288, digitRow289, digitRow290, digitRow291, digitRow292, digitRow293, digitRow294, digitRow295,
  digitRow296, digitRow297, digitRow298, digitRow299, digitRow300, digitRow301, digitRow302, digitRow303,
  digitRow304, digitRow305, digitRow306, digitRow307, digitRow308, digitRow309, digitRow310, digitRow311,
  digitRow312, digitRow313, digitRow314, digitRow315, digitRow316, digitRow317, digitRow318, digitRow319,
  digitRow320, digitRow321, digitRow322, digitRow323, digitRow324, digitRow325, digitRow326, digitRow327,
  digitRow328, digitRow329, digitRow330, digitRow331, digitRow332, digitRow333, digitRow334, digitRow335,
  digitRow336, digitRow337, digitRow338, digitRow339, digitRow340, digitRow341, digitRow342, digitRow343,
  digitRow344, digitRow345, digitRow346, digitRow347, digitRow348, digitRow349, digitRow350, digitRow351,
  digitRow352, digitRow353, digitRow354, digitRow355, digitRow356, digitRow357, digitRow358, digitRow359,
  digitRow360, digitRow361, digitRow362, digitRow363, digitRow364, digitRow365, digitRow366, digitRow367,
  digitRow368, digitRow369, digitRow370, digitRow371, digitRow372, digitRow373, digitRow374, digitRow375,
  digitRow376, digitRow377, digitRow378, digitRow379, digitRow380, digitRow381, digitRow382, digitRow383,
  digitRow384, digitRow385, digitRow386, digitRow387, digitRow388, digitRow389, digitRow390, digitRow391,
  digitRow392, digitRow393, digitRow394, digitRow395, digitRow396, digitRow397, digitRow398, digitRow399,
  digitRow400, digitRow401, digitRow402, digitRow403, digitRow404, digitRow405, digitRow406, digitRow407,
  digitRow408, digitRow409, digitRow410, digitRow411, digitRow412, digitRow413, digitRow414, digitRow415,
  digitRow416, digitRow417, digitRow418, digitRow419, digitRow420, digitRow421, digitRow422, digitRow423,
  digitRow424, digitRow425, digitRow426, digitRow427, digitRow428, digitRow429, digitRow430, digitRow431,
  digitRow432, digitRow433, digitRow434, digitRow435, digitRow436, digitRow437, digitRow438, digitRow439,
  digitRow440, digitRow441]

private def hints : Array ℕ := #[
  0x0,
  0xc41802f05c0b41602b0540a41402704c094120230440841001f03c0740e01b0340640c01702c0540a0130240440800f01c0340600b0140240400700c0140200300400400000,
  0x2f85e0ba1702d85a0b21602b8560aa150298520a21402784e09a1302584a0661242404708c114220430841042003f07c0f41e03b0740e41c03706c0d41a03306406800800,
  0x1120000008810e21842884106208408800fe1f83e87c0f61e83c8780ee1d83a85206a1d0398720e21c03786e0da1903606b0d41a4340670cc194320630c4104308600220c801000,
  0x1602bc0000015c2b4560ab1542a45409314e298528a4146288508a013e2784e89c06e26c4d09913025c4b0950d219c4a0931242444808011e2384685611822c450270c00cc01800,
  0x1a43446800000033c670cd19832c4b895194324418c818e318628c018830c1d0c2072304600bf17c2f45e0a01761a85d0b90f02e05b8b616a1385a0b31642c40f88a0c20d002000,
  0x1e63c8788f0000000778ee1da3b0758991d43a4740d51ce398670c31ca2d0720a407638c7108d1c23806f8de1ba1906e0db1b43646c0381ae3586a8d41a60205888b0820d402800,
  0x21a4308290b214000001092103a48389c20c41482103192408808c72001187f8a607a3f87e8fc1f63e83f0631f21bc7c0f715a1507b0c41ea36c760f404a34c5908c0c40d803000,
  0x2544a4940de24e4980000024a490918a02041889112124047c8f09523a4708d91a07e4648c06e22e4588a90f1b21c88a0432264488891021e438780131e8350598560c60dc03800,
  0x1d639c720e11b835c58800000264730a41c036c6b08b1e63bc750ce07637c6d0d50823c8770e918638c6f0d91a80d4788ed1d0394710dd1b034c028f01d83545a08d0c80e004000,
  0x2862e4a11412605009f93e0000008b09327a3e07693c2764e89c8d12701ac479370864d89a9342664c84403f2621d87b93025e4b89692c25603c6990e1b63582708e0ca0e404800,
  0x2ac554aa153212368a909d2a2000000ab0f43f0a814f2363283a83429c534a314c08a52ca50ff29212ca412028e1e49a88e28c514721440384ac6c10f1ea35c5a88f0cc0e805000,
  0x2d059cb309f2ca590b196223a584000002c0400af8772bc5749f8b2200524a592108e538ae04d2b6568ac9251ca1f0ac12e2ae4e06801e2884b06e9101880e05b0800ce0ec05800,
  0x250598969152ee5d86297514a5d0b9800000414aa1722e25c02d8b62ce5bca816e09217c789422da204b612a2d61fc7e9342d45a4180d01c84b4711111ec3605b8900d00f006000,
  0x3085c4b69473066087c9813001b4bf860000000bc17e2aa4c4be8ba1ba260a98420945f0bd8cb2d65e8bc8d42f02085d93a24c048b493828a4b8729120a83645c0910d20f406800,
  0x30463cb918e31a5a84314031862cad08c31400000176252154c48bd2b21706b93c098620c398630a33cb21123082144d13e05a498b515728c4bc7411315a3683c0920d40f807000,
  0x2724cc968652804f09b1301ac5089e88f26234c000001a24c89603927e4ec9a92f09c5047c1370ec438a19162702209580927c4e89a12e11c4c0768431ee36c5c8930d60fc07800,
  0xe6578711971dc630ae0ae30e6583809232a3d8ca000000120c98c02c6460a614a0a05ecc919232248cc811c2f82240c12b1342ec7e95826a3dc789141f03705d0940d810008000,
  0x10e2104087e0f61e03a8740e21b8360690cc18c30832000000430831001f43d0770a41cc3806d0d61a0328620c00084488810a2083f87c0f21d81a8720de190350670c810408800,
  0x2f6514b897e2f4448c197d2f02e0c08982740f4bf84a2d2000000cb25c5b4aa9790a86085d082122600a992601a180be1383085e0b58e528e4c46a0d91f23745d8690da10809000,
  0x24446c8a9111664a49211f2321c88703724e4088e9172263d000000242468879100ac4a09191e2304507800724c1888e116224350951252400fc6c90f0c6378500950dc10c09800,
  0x2826388899033e63c5099e33a1788589f32e41c2c8c233866ccd000000384a397e0b0558ca9993305cc178f02a6194c81432c85e4b61592902206f1150fc37c5e0960de1100a000,
  0x3526a0b610730255cd38572fe6987d0a31cc42cd29a41504f4d188a000000a69a20b43ac361a13400a0b99143001a09190e19e5e84095a0964c8719161f43805e8970e01140a800,
  0x3104ecb80df19a130c999f0fa684a68a713c0d8d691a3585bcd58b4288000001aa0b84348e16103a680cc1181221acc887630a5acb695b2924cc619171f63845f0980e21180b000,
  0x34c6c8bb8582e862cd898d15262cd48aa3363b0cb1b035e6b8920b82b6680000000bc348ca0292c2684cc91e1041b4c913730c32ca104d1fe4d07486e1f82345f8990e411c0b800,
  0x2f81007b190128248c88dc32c6488a0ae0a03dcc614c2b065cb18bb2bc64c95800000224081942381b0ca9231741c0c90f830e5ec7895c2944d4771181fa3886009a0e61200c000,
  0x1603cc951432d06109c8872446a4d30b036c3ec661b5368418560bf2ca614a41b3000000448d221a3acab1283041ccbd9413105f02f94e2964d8791191fc38c6089b0e81240c800,
  0xbe1742d8590ae1542985109e13425833090118220420800f81e03a0700d81a0320020000005e0b81682c0560a81482804e0981282484708a10c2083f07a0ec1c83706a0cc0d000,
  0x36c6d0bb0bc2ea5c8d59b729e6c0d188b36a410819b0350320d20c60f845ca88230646cc00000354688bf1102f21dca512f278108b71212984dc6a91a14c2906109c0a41280d800,
  0x29c4806c1561565183c8f52a83f02288e16a424a794a28a198a90ca2925100515106852095800000534a390f2aa1e8a61351ae54ca814b28c23c6d11b1fe3901d09d0ea12c0e000,
  0x1f66b4b599f330620d50be35856cd08912e0434389ab26629cc88cd2c2058a211706c614c99a00000007091a2da1f48c13b0b8260b794929a1ac6f91c08c2d06189e0ec1300e800,
  0x2965605b1642ba568961682c011cab8672c42c8929102cc57cae0d0016584a487c070594af15b2880000012125c200b193f2b2374b390029c4e01d91d2003946209f0ee1340f000,
  0x198324628c217c1a85b8b30c234867897190310608bc1722d4588041a0334650c60742fc5d8b81682280000019620c6003917a2e85b0b20683446709518e30c600a00f01380f800,
  0x26c6c45b89633c214a91830a66c8d289b1de3e4d39aa218628160b12b8644a91a40782b0b192435668ccd000000218c992c3125f42d93f0ea4e47511e202338628a10f213c10000,
  0x36a6bc3f9952c4624751273706647009e3703f8b01b615e098c50b52be29c330c807c418cb9ae2de4f4cd8f4000000241320aa4c4b815d1944e87791f204398630a20f414010800,
  0x1e439cb398f108638d905d35a6c4d10a235c404ce9b30622bc860b92cc4cca29a80806d0ac1af3582a0ce1132d2000000d1252554b895e2364ec7992019239c638a30f614411000,
  0x368688ba97936e4bcd196e2084dcd40a618c270a881b3666d8d50bc2206aca51b00846d4a61b0234690611170940c8000002ec5f8b907729e4f045921206354640a40f814811800,
  0x2326b04819c21061c279b93722a8c00a93704281515133a580d38c124a1c4a7903088330c619635a6942c91d2fe184ca0000005e0aa15f2a03b46b1222083a0418a50fa14c12000,
  0x20c31c7e86f1ea230861082063fc7d0ad1e80188509c2023f87c8c41644348490408c3ec7b8ec06c42c8390207a18c7b0d3000000829001f83e06d86220a3a4648a60fc15012800,
  0x1fc288b799923e0f8c495d2be6bc990af0423d0dc0c635c6e0778c82c45c05a9b50906d82819b13c398cb927274198ca931314000001600f44f47010220c3a8650a70fe15413000,
  0x1582a0528a113a2684b0941202344500315e2b4548a61442784d8970ce2444708b0662c0570aa14e28c4f8371301a44908f1181800000015624c520a01382644a89310015813800,
  0x1c628c3416c0b42f4d217a34e6800a88a2643e8c01a8344380d28cf2ae684229a30966988a1a929a3e88590e3021b03813d2b45fcb98000004587312320e3ac4b8a810215c14000,
  0x17e6b89a19b30c6348f17732805cd008d35e3fc55137362664d90d208e56c7e1b009a6a4c918b3426982f0721701b8cb1423161b4ba1610000004c9241d23b0658a910416014800,
  0x182670a80443723a0d290a048650d38902be40cdc90435a6e0298612c06b0aa14f09e488cb0a90fa5fcce9192f01c4c38d63186005291d2a2000001252103b4660aa10616415000,
  0x2ca1ecba19836e618cd02e2145dcbd0942ba420dc96e0ba49cc18b32d02f87a9b70a221c6e18d33e15ccf11f2fa1d057130280604ba96213a4f8000002123b8668ab10816815800,
  0x1364041e19e2fa6281019a34a478d2096312430279a33643a8a90b72586a83c9ab0a64e4c89b132669c509243061d4ae13610c3e4629632a44fc588000003bc670ac10a16c16000,
  0x30a44cb515927c038c51861d06345e89a07c230c392f31c6244286a2b4620a31720aa6104918b09855cc79292241e0c613c2d4608bb1641b45006b926000000678ad10c17016800,
  0xe8144b719a0564f8be9b73726182d09d23e3d4841b7108588cf0be2ba660559750ae5a04a17419a604cf8b32f41ec7714031a60cbb9652124c06e127214000000ae10e17417000,
  0x290674b9814334564cf19808866cb60a13321bcce17931e6544b0c22c867cab0bc0b250cc80581be41cc81112fc1f8cb86531c51c8a89f2a6504708de2163c00000011017817800,
  0x925a4061732dc5a81e1742a04d0340a52de3f4481752ce1fc5b8c516c5ac6c1760b64a87b1772e05b0889152e22047112d2e45b4969662a85087212820a3c46800000017c18000,
  0x366088b499d0a244c8087b3386b8518a814431cd61a21ce6bcd88c92b06b4901b40ba3cc201b22766a0c711b28a210af13331e5c4b31672aa2e4739292183c8688af00000018800,
  0x326cc249480e86144d9651822fc718ac1fc4188c9b41e46d49b0cc2963eca71b60be2c0be1a63106a4a09222f621c39939304610941682ac50c7592a21a3cc690b011200000000,
  0x0]

private theorem rows_nonempty : 0<rows.size := by decide

private theorem covers_0 : coversAt 53 rows rows_nonempty hints 0 = true := by decide +kernel
private theorem covers_1 : coversAt 53 rows rows_nonempty hints 1 = true := by decide +kernel
private theorem covers_2 : coversAt 53 rows rows_nonempty hints 2 = true := by decide +kernel
private theorem covers_3 : coversAt 53 rows rows_nonempty hints 3 = true := by decide +kernel
private theorem covers_4 : coversAt 53 rows rows_nonempty hints 4 = true := by decide +kernel
private theorem covers_5 : coversAt 53 rows rows_nonempty hints 5 = true := by decide +kernel
private theorem covers_6 : coversAt 53 rows rows_nonempty hints 6 = true := by decide +kernel
private theorem covers_7 : coversAt 53 rows rows_nonempty hints 7 = true := by decide +kernel
private theorem covers_8 : coversAt 53 rows rows_nonempty hints 8 = true := by decide +kernel
private theorem covers_9 : coversAt 53 rows rows_nonempty hints 9 = true := by decide +kernel
private theorem covers_10 : coversAt 53 rows rows_nonempty hints 10 = true := by decide +kernel
private theorem covers_11 : coversAt 53 rows rows_nonempty hints 11 = true := by decide +kernel
private theorem covers_12 : coversAt 53 rows rows_nonempty hints 12 = true := by decide +kernel
private theorem covers_13 : coversAt 53 rows rows_nonempty hints 13 = true := by decide +kernel
private theorem covers_14 : coversAt 53 rows rows_nonempty hints 14 = true := by decide +kernel
private theorem covers_15 : coversAt 53 rows rows_nonempty hints 15 = true := by decide +kernel
private theorem covers_16 : coversAt 53 rows rows_nonempty hints 16 = true := by decide +kernel
private theorem covers_17 : coversAt 53 rows rows_nonempty hints 17 = true := by decide +kernel
private theorem covers_18 : coversAt 53 rows rows_nonempty hints 18 = true := by decide +kernel
private theorem covers_19 : coversAt 53 rows rows_nonempty hints 19 = true := by decide +kernel
private theorem covers_20 : coversAt 53 rows rows_nonempty hints 20 = true := by decide +kernel
private theorem covers_21 : coversAt 53 rows rows_nonempty hints 21 = true := by decide +kernel
private theorem covers_22 : coversAt 53 rows rows_nonempty hints 22 = true := by decide +kernel
private theorem covers_23 : coversAt 53 rows rows_nonempty hints 23 = true := by decide +kernel
private theorem covers_24 : coversAt 53 rows rows_nonempty hints 24 = true := by decide +kernel
private theorem covers_25 : coversAt 53 rows rows_nonempty hints 25 = true := by decide +kernel
private theorem covers_26 : coversAt 53 rows rows_nonempty hints 26 = true := by decide +kernel
private theorem covers_27 : coversAt 53 rows rows_nonempty hints 27 = true := by decide +kernel
private theorem covers_28 : coversAt 53 rows rows_nonempty hints 28 = true := by decide +kernel
private theorem covers_29 : coversAt 53 rows rows_nonempty hints 29 = true := by decide +kernel
private theorem covers_30 : coversAt 53 rows rows_nonempty hints 30 = true := by decide +kernel
private theorem covers_31 : coversAt 53 rows rows_nonempty hints 31 = true := by decide +kernel
private theorem covers_32 : coversAt 53 rows rows_nonempty hints 32 = true := by decide +kernel
private theorem covers_33 : coversAt 53 rows rows_nonempty hints 33 = true := by decide +kernel
private theorem covers_34 : coversAt 53 rows rows_nonempty hints 34 = true := by decide +kernel
private theorem covers_35 : coversAt 53 rows rows_nonempty hints 35 = true := by decide +kernel
private theorem covers_36 : coversAt 53 rows rows_nonempty hints 36 = true := by decide +kernel
private theorem covers_37 : coversAt 53 rows rows_nonempty hints 37 = true := by decide +kernel
private theorem covers_38 : coversAt 53 rows rows_nonempty hints 38 = true := by decide +kernel
private theorem covers_39 : coversAt 53 rows rows_nonempty hints 39 = true := by decide +kernel
private theorem covers_40 : coversAt 53 rows rows_nonempty hints 40 = true := by decide +kernel
private theorem covers_41 : coversAt 53 rows rows_nonempty hints 41 = true := by decide +kernel
private theorem covers_42 : coversAt 53 rows rows_nonempty hints 42 = true := by decide +kernel
private theorem covers_43 : coversAt 53 rows rows_nonempty hints 43 = true := by decide +kernel
private theorem covers_44 : coversAt 53 rows rows_nonempty hints 44 = true := by decide +kernel
private theorem covers_45 : coversAt 53 rows rows_nonempty hints 45 = true := by decide +kernel
private theorem covers_46 : coversAt 53 rows rows_nonempty hints 46 = true := by decide +kernel
private theorem covers_47 : coversAt 53 rows rows_nonempty hints 47 = true := by decide +kernel
private theorem covers_48 : coversAt 53 rows rows_nonempty hints 48 = true := by decide +kernel
private theorem covers_49 : coversAt 53 rows rows_nonempty hints 49 = true := by decide +kernel
private theorem covers_50 : coversAt 53 rows rows_nonempty hints 50 = true := by decide +kernel
private theorem covers_51 : coversAt 53 rows rows_nonempty hints 51 = true := by decide +kernel
private theorem covers_52 : coversAt 53 rows rows_nonempty hints 52 = true := by decide +kernel

private theorem coverage : covers 53 rows rows_nonempty hints = true := by
  apply covers_of_each
  intro b
  fin_cases b
  · exact covers_0
  · exact covers_1
  · exact covers_2
  · exact covers_3
  · exact covers_4
  · exact covers_5
  · exact covers_6
  · exact covers_7
  · exact covers_8
  · exact covers_9
  · exact covers_10
  · exact covers_11
  · exact covers_12
  · exact covers_13
  · exact covers_14
  · exact covers_15
  · exact covers_16
  · exact covers_17
  · exact covers_18
  · exact covers_19
  · exact covers_20
  · exact covers_21
  · exact covers_22
  · exact covers_23
  · exact covers_24
  · exact covers_25
  · exact covers_26
  · exact covers_27
  · exact covers_28
  · exact covers_29
  · exact covers_30
  · exact covers_31
  · exact covers_32
  · exact covers_33
  · exact covers_34
  · exact covers_35
  · exact covers_36
  · exact covers_37
  · exact covers_38
  · exact covers_39
  · exact covers_40
  · exact covers_41
  · exact covers_42
  · exact covers_43
  · exact covers_44
  · exact covers_45
  · exact covers_46
  · exact covers_47
  · exact covers_48
  · exact covers_49
  · exact covers_50
  · exact covers_51
  · exact covers_52

/-- A prime 53 dividing none of the seven subset sums gives an eleven-colouring. -/
theorem avoids_eleven_of_auxiliary_53 {a b c : ℤ}
    (h : ¬(53 : ℤ) ∣ a*b*c*(a+b)*(a+c)*(b+c)*(a+b+c)) : AvoidsThree a b c 11 :=
  avoids_of_tables (by decide : Nat.Prime 53) rows rows_nonempty hints coverage h

end TruthMines.RadoBoundedness.AuxiliaryDigitCertificate
