import SigabaNeoStd.Lattices.GPU.Run.Gather.Start
import SigabaNeoStd.Lattices.GPU.Run.Raw.Width

namespace SigabaNeo.Lattices.GPU.Gather
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Raw

variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N : Mem} {j : ℕ}

def outputRegs (t : Id p) (L : Layout) : SymRegs :=
  [(51,1),(49,u p.width*u (k t)+u (L.outAddrs 0)),(43,u p.width),
   (41,u (p.width*p.degree)),(40,u (p.width*1*p.degree)),(28,1),(27,0),(13,1)]

def fields (t : Id p) (L : Layout) (f : Data) : SymRegs :=
  [(47,u p.width*u (k t)+u (L.inAddrs 1)),(45,f.index),(37,u p.width),
   (35,u (p.width*p.degree)),(34,u (p.width*p.count*p.degree)),(12,u p.count)] ++ outputRegs t L

def firstDivide (t : Id p) (L : Layout) (f : Data) : SymRegs :=
  (55,1)::(52,1)::fields t L f

def secondDivide (t : Id p) (L : Layout) (f : Data) : SymRegs :=
  (68,1)::(65,f.index)::(56,0)::fields t L f

def source (t : Id p) (L : Layout) (f : Data) := addPtr (L.inAddrs 1)
  (p.width*(f.index.toNat*p.degree+k t))
def destination (t : Id p) (L : Layout) := addPtr (L.outAddrs 0) (p.width*k t)
def value (t : Id p) (f : Data) := truncate p.width (f.src (f.index.toNat*p.degree+k t))
def readRegs (t : Id p) (L : Layout) (f : Data) : SymRegs :=
  (79,if p.width = 4 then 1 else 0)::(78,source t L f)::(56,0)::outputRegs t L
def readValue (t : Id p) (L : Layout) (f : Data) : SymRegs := (80,value t f)::readRegs t L f
def writeRegs (t : Id p) (L : Layout) (f : Data) : SymRegs :=
  [(87,if p.width = 4 then 1 else 0),(86,destination t L),(80,value t f),(51,1),(28,1),(27,0)]
def tailRegs : SymRegs := [(51,1),(28,1),(27,0)]

theorem descriptors (D : Device p P L f) (h : Abs s 26 ((29,0)::guards t f)) :
    ∃ a, LaneOf P t f s a blank ∧ Abs a 53 (firstDivide t L f) := by
  have r₀ := (D.src t).dword (by decide : 4 < 96)
  have r₁ := (D.dst t).dword (by decide : 4 < 96)
  have w : p.width < 2^32 := by have := p.hw;omega
  change Load _ _ _ _ 4 _ (low32 (u (p.width+2^32*0))).toNat at r₀ r₁
  rw [width_field w] at r₀ r₁
  have ex : f.index * 1 + 0 = f.index := by simp
  refine straight h (D.codeEq t) (D.window t) 27
    [u (L.inAddrs 1),u (p.width*p.count*p.degree),u (p.width*p.degree),u p.width,u p.width,
     u (L.outAddrs 0),u (p.width*1*p.degree),u (p.width*p.degree),u p.width,u p.width]
    (firstDivide t L f) rfl ?_
  ptx_trace And.intro (rfl : look ((29,0)::guards t f) 29 = some 0) <|
    And.intro ((D.src t).word (by decide : 0 < 96)) <|
    And.intro ((D.src t).word (by decide : 1 < 96)) <|
    And.intro ((D.src t).word (by decide : 2 < 96)) <|
    And.intro ((D.src t).word (by decide : 3 < 96)) <|
    And.intro r₀ <|
    And.intro ((D.dst t).word (by decide : 0 < 96)) <|
    And.intro ((D.dst t).word (by decide : 1 < 96)) <|
    And.intro ((D.dst t).word (by decide : 2 < 96)) <|
    And.intro ((D.dst t).word (by decide : 3 < 96)) <|
    And.intro r₁ <|
    And.intro (rfl : some (1:UInt64) = some 1) <| And.intro (rfl : some (1:UInt64) = some 1) <|
    And.intro (rfl : some (u p.width*u (k t)+u (L.inAddrs 1)) =
      some (u p.width*u (k t)+u (L.inAddrs 1))) <| And.intro (congrArg some ex) <|
    expect ([(37,u p.width),(35,u (p.width*p.degree)),(34,u (p.width*p.count*p.degree)),
      (12,u p.count)] ++ outputRegs t L)

theorem columns (D : Device p P L f) (h : Abs s 53 (firstDivide t L f))
    (hi : f.index.toNat < p.count) :
    ∃ a, LaneOf P t f s a blank ∧ Abs a 70 (secondDivide t L f) := by
  obtain ⟨a,r,ha⟩ := taken (R := Block.ro 1) (M := P.init)
    (N := results P.init 0 (fun _ : Fin 1 => p.output f)) h (D.codeEq t)
    (p := 55) (dest := 58) (v := 1) rfl rfl (by decide)
  obtain ⟨b,r',hb⟩ := straight (R := Block.ro 1) (M := P.init)
    (N := results P.init 0 (fun _ : Fin 1 => p.output f))
    ha (D.codeEq t) (D.window t) 1 [] ((59,0)::firstDivide t L f) rfl (by live)
  obtain ⟨c,div,hc⟩ := unsigned (R := Block.ro 1) (M := P.init)
    (N := results P.init 0 (fun _ : Fin 1 => p.output f))
    hb (D.codeEq t) true 32 60 59 52 0 1 rfl rfl rfl (by decide) (by decide) (by decide)
  have eq : f.index + 0 + 0 * u p.count = f.index := by simp
  have m : (f.index ||| u p.count) &&& 18446744069414584320 = 0 := by
    exact (Grid.Index.high_mask _ _).mpr ⟨hi.trans p.limit,
      by rw [toNat_ofNat_lt (by have := p.limit;omega)];exact p.limit⟩
  have flag : (if ((f.index + 0 + 0 * u p.count) ||| u p.count) &&& 18446744069414584320 = 0
      then (1:UInt64) else 0) = 1 := by rw [eq,ite_eq_left m]
  obtain ⟨_,step,hd⟩ := straight (R := Block.ro 1) (M := P.init)
    (N := results P.init 0 (fun _ : Fin 1 => p.output f))
    hc (D.codeEq t) (D.window t) 10 [] (secondDivide t L f) rfl
    ⟨congrArg some flag,congrArg some eq,by live⟩
  exact ⟨_,r.before (r'.before (div.before step)),hd⟩

theorem address (D : Device p P L f) (h : Abs s 70 (secondDivide t L f))
    (hi : f.index.toNat < p.count) :
    ∃ a, LaneOf P t f s a blank ∧ Abs a 84 (readRegs t L f) := by
  obtain ⟨a,r,ha⟩ := taken (R := Block.ro 1) (M := P.init)
    (N := results P.init 0 (fun _ : Fin 1 => p.output f)) h (D.codeEq t)
    (p := 68) (dest := 73) (v := 1) rfl rfl (by decide)
  have ix := hi.trans p.limit
  have eq := toNat_ofNat_lt (n := p.count) (by have := p.limit;omega)
  obtain ⟨b,r',hb⟩ := straight (R := Block.ro 1) (M := P.init)
    (N := results P.init 0 (fun _ : Fin 1 => p.output f))
    ha (D.codeEq t) (D.window t) 2 [] ((71,f.index)::(70,u p.count)::secondDivide t L f)
    rfl ⟨congrArg some ((low_iff _).mpr ix),congrArg some (low32_ofNat p.limit),by live⟩
  obtain ⟨c,div,hc⟩ := unsigned (R := Block.ro 1) (M := P.init)
    (N := results P.init 0 (fun _ : Fin 1 => p.output f))
    hb (D.codeEq t) true 32 72 71 70 f.index (u p.count) rfl rfl rfl ix
      (by rw [eq];exact p.limit) (by rw [eq];exact p.hc)
  have zero : low32 (f.index / u p.count) = 0 := by
    rw [low_div _ _ ix,← UInt64.toNat_inj,UInt64.toNat_div,eq,Nat.div_eq_of_lt hi]
    rfl
  let q := low32 (f.index / u p.count)
  have ex : u p.width * u (k t) + u (L.inAddrs 1) + q * u (p.width*p.count*p.degree) +
      (f.index-q*u p.count) * u (p.width*p.degree) = source t L f := by
    simp only [q,zero,UInt64.zero_mul,UInt64.sub_zero,UInt64.add_zero]
    conv_lhs => arg 2; arg 1; rw [← (show u f.index.toNat = f.index from UInt64.ofNat_toNat)]
    simp only [source,addPtr,← UInt64.ofNat_mul,← UInt64.ofNat_add]
    congr 1
    ring
  obtain ⟨_,step,hd⟩ := straight (R := Block.ro 1) (M := P.init)
    (N := results P.init 0 (fun _ : Fin 1 => p.output f))
    hc (D.codeEq t) (D.window t) 8 [] (readRegs t L f) rfl
    ⟨congrArg some (eqWidth p.hw),congrArg some ex,by live⟩
  exact ⟨_,r.before (r'.before (div.before step)),hd⟩

end SigabaNeo.Lattices.GPU.Gather
