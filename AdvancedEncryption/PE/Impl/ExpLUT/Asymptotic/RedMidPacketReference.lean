import PE.Impl.ExpLUT.Prog.RedKeyC3MH

/-! Finite analyzer checks for all packet-builder phases. Both generator literals use a
reference length above the VM unrolling threshold so their family lengths may grow. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.MidCost.Packet
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.RedKeyC4
open AdvancedEncryption.ExpLUT.Prog.RedKeyC3M AdvancedEncryption.ExpLUT.Prog.RedKeyPkt

def constRefs := m3ConstL.set 0 (rKc, 256)
def pubRefs := m3PbL.set 7 (pbKg, 256)
def constants : AD := .s (.a (.c (.clr 6))) (.s (.a (.c (bitsC 5 rB1 6))) (twL constRefs))
def publicTemplates := twL pubRefs

def hints8 : List C4H := [C4H.box [(0, 1241352068610025125091615224823481750257664), (5, 113890483627513607882465607680), (6, 84179922676305812471114891264), (7, 288230376151711744), (53, 3298534883737)], C4H.box [(0, 1241352068610243002538548474956690009096192)], C4H.box [(0, 1241352068610247954298705904708165757304832)], C4H.box [(36, 144115188075855872)], C4H.box [(0, 1241352068610243002538548619071878084952064)], C4H.box [(0, 1241352068610401459468047119233779849232384)], C4H.box [(0, 1241352068610406411228204693101543184924672)], C4H.box [(0, 1241352068610411362988361834622642781421568)], C4H.box [(36, 144115188075855872)], C4H.box [(0, 1241354238993598219637801732241111837048832), (51, 46), (53, 144115188075855872)], C4H.box [(0, 1241354288320497608150215061955148884475904), (50, 144116287587483648)], C4H.box [(0, 1241354288320715485597154653253389504217088)], C4H.box [(0, 1241354288320720437357312083004865252425728)], C4H.box [(0, 1241354288320873942526653297530479344353280)], C4H.box [(0, 1241354288320883846046968012919342276542464)], C4H.box [(0, 1241354337647396996662628391669185931902976), (50, 144116287587483648)], C4H.box [(0, 1241354337647614874109567982967426551644160)], C4H.box [(0, 1241354337647619825869725412718902299852800)], C4H.box [(0, 1241354337647773331039066627244516391780352)], C4H.box [(0, 1241354337647783234559381342633379323969536)]]

def reference : AD := .s constants (.s m3Cf (.s (.a (.c pkMoveC)) (.s (twL m3SwL)
  (.s (.a (.c pkWalkC)) (.s publicTemplates (.s (.a (.c pbPubC)) (.s (twL m3LpL) (.a (.c pkFinC)))))))))

def allHints := m3H0 ++ m3H1 ++ m3H2 ++ m3H3 ++ m3H4 ++ m3H5 ++ m3H6 ++ m3H7 ++ hints8

set_option maxHeartbeats 3600000 in
theorem checked : m3Ok (2^150) (2^24) (2^16) reference m3In allHints (c4In.set 31 256) (2^610) = true := by
  decide +kernel

end AdvancedEncryption.ExpLUT.Asymptotic.MidCost.Packet
