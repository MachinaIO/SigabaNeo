import ExpLUT.InitRingFinite

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace Fixtures

/-- L=4 uses the legacy prefix of the same 14-modulus sequence. -/
def primes : List Nat := [1073741441,1073740609,1073739937,1073739649,1073739617,1073739361,1073739169,1073739041,1073738977,1073738753,1073738273,1073737537,1073737409,1073737057]
def generators : List Nat := [3,11,5,7,3,11,7,3,5,3,3,5,3,5]
def roots : List Nat := [915968037,953776527,938295378,593127012,46947055,3916344,996524660,518759259,538765986,390390415,356194614,730355322,467331519,156695323]
def scales : List Nat := [1006632601,1006631821,1006631191,1006630921,1006630891,1006630651,1006630471,1006630351,1006630291,1006630081,1006629631,1006628941,1006628821,1006628491]
def inverses : List (List Nat) := [
  [0,824663761,867416239,382879261,809425424,329865121,876666443,1001709047,961745910,971078463,270807096,105338493,289472362,846204729],
  [249077041,0,611967851,213629451,899473409,907688322,858245683,722445592,62503188,925058333,543763860,1006279417,708331147,115777391],
  [206323987,461772375,0,712098170,963010219,892918670,938123675,190540745,321003215,579492452,928551307,772643636,244224292,822825585],
  [690861541,860110967,361641576,0,1040185254,712097979,427258711,619872374,305184739,765757883,99102297,389941615,91555288,914250650],
  [264314642,174266369,110729431,33554364,0,398457966,841255465,773614066,1018374311,873655490,638331012,1056702278,388548999,791461651],
  [743875681,166051232,180820788,361641479,675281556,0,531277193,533514086,265638549,337309378,914848694,112436332,1055585086,760097717],
  [197073143,215493775,135615591,646480747,232483801,542462073,0,260046174,531277098,327800052,957496518,1009918578,116524912,633972590],
  [72030155,351293962,883199033,453866924,300125136,540225116,813692964,0,520092317,473488964,43340998,501886628,715167012,1021240840],
  [111993324,1011237326,752736435,768554719,55364699,808100717,542461976,553646693,0,915554026,144893659,929826881,284184327,697369849],
  [102660547,148680677,494246846,307981127,200083424,736429792,745938990,600249950,158184760,0,498840906,168654498,868417086,769216111],
  [802933546,529975566,145187191,974637225,435407806,158889740,116241852,1030398012,928845223,574897624,0,978910173,992958553,366448091],
  [968402565,67458313,301094574,683797267,17035292,961302838,63819056,571851710,143910849,905084064,94827429,0,528480131,642005282],
  [784267992,365407351,829515070,982184170,685189819,18152356,957214066,358570942,789554235,205320580,80778921,545257343,0,582624369],
  [227533257,957962835,250912145,159486792,282276079,313640013,439765332,52496314,376367881,304521427,707289767,431731968,491112849,0]]

def fixture : Tables where
  q i := primes[i]?.getD 0
  root i := roots[i]?.getD 0
  normalization i := scales[i]?.getD 0
  cross d t := (inverses[d]?.getD [])[t]?.getD 0

theorem size {b : Bool} {t : Nat} (ht : t < 2*(setupMode b).L) :
    512 < fixture.q t ∧ fixture.q t < 2^31 ∧ fixture.q t%2 = 1 := by
  have h : ∀ t : Fin 14, 512 < fixture.q t ∧ fixture.q t < 2^31 ∧
      fixture.q t%2 = 1 := by decide +kernel
  exact h ⟨t,by cases b <;> simp [Mode.L] at ht <;> omega⟩

theorem valid (b : Bool) : Fourier.Valid fixture (setupMode b).L := by
  have bound : 2*(setupMode b).L ≤ 14 := by cases b <;> decide
  have hz : ∀ t : Fin 14, (fixture.root t)^16%fixture.q t = fixture.q t-1 ∧
      16*fixture.normalization t % fixture.q t = 1 := by decide +kernel
  have cross : ∀ t d : Fin 14, t < d →
      fixture.q d*fixture.cross d t % fixture.q t = 1 := by decide +kernel
  constructor
  · intro t ht
    have sz := size ht
    have h := (hz ⟨t,by omega⟩).1
    change fixture.root t ^ 16 % fixture.q t = fixture.q t-1 at h
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, h,Nat.cast_sub (by omega),ZMod.natCast_self,
      Nat.cast_one,zero_sub]
  · intro t ht
    have h := (hz ⟨t,by omega⟩).2
    change 16*fixture.normalization t % fixture.q t = 1 at h
    have eq := congrArg (fun k : Nat => (k : ZMod (fixture.q t))) h
    simpa only [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using eq
  · intro d hd _
    exact Nat.odd_iff.mpr (size hd).2.2
  intro d hd _ t ht
  have sz := size (b := b) (t := t) (by omega)
  change _ % fixture.q t = 1 % fixture.q t
  rw [Nat.mod_eq_of_lt (show 1 < fixture.q t by omega)]
  exact cross ⟨t,by omega⟩ ⟨d,by omega⟩ ht

theorem crt (b : Bool) : Compact16.CRT fixture (setupMode b).L := by
  constructor
  · intro t ht;have := size ht;omega
  · cases b <;> decide +kernel
  · cases b <;> decide +kernel
  · have h : ∀ b : Bool, ∀ t : Fin (setupMode b).L,
        fixture.q t ∣ Compact16.smallMod fixture (setupMode b).L := by decide +kernel
    exact fun t ht => h b ⟨t,ht⟩
  · have h : ∀ b : Bool, ∀ t : Fin (2*(setupMode b).L), (setupMode b).L ≤ t.val →
        fixture.q t ∣ fixture.aux (setupMode b).L := by decide +kernel
    exact fun t ht => h b ⟨t,ht⟩
  · have h : ∀ b : Bool, ∀ t : Fin (setupMode b).L,
        Nat.Coprime (Compact16.smallMod fixture (setupMode b).L / fixture.q t) (fixture.q t) := by decide +kernel
    exact fun t ht => h b ⟨t,ht⟩
  have h : ∀ b : Bool, ∀ t d : Fin (setupMode b).L, d.val ≠ t.val →
      fixture.q t ∣ Compact16.smallMod fixture (setupMode b).L / fixture.q d := by decide +kernel
  exact fun t ht d hd => h b ⟨t,ht⟩ ⟨d,hd⟩

end Fixtures
end ExpLUT.InitPTX.Ring
